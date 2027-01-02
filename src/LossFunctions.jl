module LossFunctionsModule

using DispatchDoctor: @stable
using DynamicExpressions:
    AbstractExpression,
    AbstractExpressionNode,
    ArrayBuffer,
    EvalContext,
    Expression,
    get_tree,
    eval_tree_array
using DynamicExpressions.EvaluateModule: reset_index!
using LossFunctions: LossFunctions
using LossFunctions: SupervisedLoss
using ..CoreModule:
    AbstractOptions,
    Dataset,
    create_expression,
    DATA_TYPE,
    LOSS_TYPE,
    is_weighted,
    get_indices,
    get_full_dataset,
    init_value
using ..ComplexityModule: compute_complexity
using ..DimensionalAnalysisModule: violates_dimensional_constraints
using ..InterfaceDynamicExpressionsModule:
    expected_array_type, takes_eval_context, _process_eval_options

function create_eval_context(dataset::Dataset, options::AbstractOptions, num_arrays::Int)
    if options.bumper isa Val{true} || !takes_eval_context(options.operators)
        return nothing
    end
    array = similar(dataset.X, axes(dataset.X, 2))
    arrays = [similar(array) for _ in 1:num_arrays]
    return EvalContext(; turbo=options.turbo, buffer=ArrayBuffer(arrays, Ref(0)))
end

function _loss(
    ::AbstractArray{T1}, ::AbstractArray{T2}, ::LT
) where {T1,T2,LT<:Union{Function,SupervisedLoss}}
    return error(
        "Element type of `x` is $(T1) is different from element type of `y` which is $(T2)."
    )
end
function _weighted_loss(
    ::AbstractArray{T1}, ::AbstractArray{T2}, ::AbstractArray{T3}, ::LT
) where {T1,T2,T3,LT<:Union{Function,SupervisedLoss}}
    return error(
        "Element type of `x` is $(T1), element type of `y` is $(T2), and element type of `w` is $(T3). " *
        "All element types must be the same.",
    )
end

function _loss(
    x::AbstractArray{T}, y::AbstractArray{T}, loss::LT
) where {T,LT<:Union{Function,SupervisedLoss}}
    if loss isa SupervisedLoss
        return LossFunctions.mean(loss, x, y)
    else
        l(i) = loss(x[i], y[i])
        return LossFunctions.mean(l, eachindex(x))
    end
end

function _weighted_loss(
    x::AbstractArray{T}, y::AbstractArray{T}, w::AbstractArray{T}, loss::LT
) where {T,LT<:Union{Function,SupervisedLoss}}
    if loss isa SupervisedLoss
        return sum(loss, x, y, w; normalize=true)
    else
        l(i) = loss(x[i], y[i], w[i])
        return sum(l, eachindex(x)) / sum(w)
    end
end

@stable(
    default_mode = "disable",
    default_union_limit = 2,
    begin
        function eval_tree_dispatch(
            tree::AbstractExpression,
            dataset::Dataset,
            options::AbstractOptions,
            eval_context,
        )
            A = expected_array_type(dataset.X, typeof(tree))
            out, complete = eval_tree_array(
                tree, dataset.X, options; eval_context=eval_context
            )
            if isnothing(out)
                return out, false
            else
                return out::A, complete::Bool
            end
        end
        function eval_tree_dispatch(
            tree::AbstractExpressionNode,
            dataset::Dataset,
            options::AbstractOptions,
            eval_context,
        )
            A = expected_array_type(dataset.X, typeof(tree))
            out, complete = eval_tree_array(
                tree, dataset.X, options; eval_context=eval_context
            )
            if isnothing(out)
                return out, false
            else
                return out::A, complete::Bool
            end
        end
    end
)

function _prediction_loss(
    prediction, dataset::Dataset{T,L}, options::AbstractOptions
)::L where {T<:DATA_TYPE,L<:LOSS_TYPE}
    if is_weighted(dataset)
        return _weighted_loss(
            prediction, dataset.y::AbstractArray, dataset.weights, options.elementwise_loss
        )
    else
        return _loss(prediction, dataset.y::AbstractArray, options.elementwise_loss)
    end
end

# Evaluate the loss of a particular expression on the input dataset.
function _eval_loss(
    tree::Union{AbstractExpression{T},AbstractExpressionNode{T}},
    dataset::Dataset{T,L},
    options::AbstractOptions,
    regularization::Bool,
    eval_context,
)::L where {T<:DATA_TYPE,L<:LOSS_TYPE}
    eval_context === nothing || reset_index!(eval_context.buffer)
    (prediction, completion) = eval_tree_dispatch(tree, dataset, options, eval_context)
    if !completion || isnothing(prediction)
        return L(Inf)
    end

    loss_val = _prediction_loss(prediction, dataset, options)

    if regularization
        loss_val += dimensional_regularization(tree, dataset, options)
    end

    return loss_val
end

# This evaluates function F:
function evaluator(
    f::F,
    tree::Union{AbstractExpressionNode{T},AbstractExpression{T}},
    dataset::Dataset{T,L},
    options::AbstractOptions,
    idx,
)::L where {T<:DATA_TYPE,L<:LOSS_TYPE,F}
    full_dataset = get_full_dataset(dataset)
    idx = @something(idx, get_indices(dataset), Some(nothing))
    if hasmethod(f, typeof((tree, full_dataset, options, idx)))
        # If user defines method that accepts batching indices, we
        # can convert the SubDataset to the old version
        return f(tree, full_dataset, options, idx)
    else
        return f(tree, dataset, options)
    end
end

# Evaluate the loss of a particular expression on the input dataset.
function eval_loss(
    tree::Union{AbstractExpression{T},AbstractExpressionNode{T}},
    dataset::Dataset{T,L},
    options::AbstractOptions;
    regularization::Bool=true,
    idx=nothing,
    eval_context=nothing,
    kws...,
)::L where {T<:DATA_TYPE,L<:LOSS_TYPE}
    eval_context = _process_eval_options(eval_context, kws, :eval_loss)
    kws = Base.structdiff((; kws...), (; eval_options=nothing))
    isempty(kws) || Base.kwerr(kws, eval_loss, tree, dataset, options)
    loss_val = if !isnothing(options.loss_function)
        f = options.loss_function::Function
        inner_tree = tree isa AbstractExpression ? get_tree(tree) : tree
        evaluator(f, inner_tree, dataset, options, idx)
    elseif !isnothing(options.loss_function_expression)
        f = options.loss_function_expression::Function
        @assert tree isa AbstractExpression
        evaluator(f, tree, dataset, options, idx)
    else
        _eval_loss(tree, dataset, options, regularization, eval_context)
    end

    return loss_val
end

# Just so we can pass either PopMember or Node here:
get_tree_from_member(t::Union{AbstractExpression,AbstractExpressionNode}) = t
get_tree_from_member(m) = m.tree
# Beware: this is a circular dependency situation...
# PopMember is using losses, but then we also want
# losses to use the PopMember's cached complexity for trees.
# TODO!

# Compute a cost which includes a complexity penalty in the loss
function loss_to_cost(
    loss::L,
    use_baseline::Bool,
    baseline::L,
    member,
    options::AbstractOptions,
    complexity::Union{Int,Nothing}=nothing,
)::L where {L<:LOSS_TYPE}
    # TODO: Come up with a more general normalization scheme.
    normalization = if baseline >= L(0.01) && use_baseline
        baseline
    else
        L(0.01)
    end
    loss_val = loss / normalization
    size = @something(complexity, compute_complexity(member, options))
    parsimony_term = size * options.parsimony
    loss_val += L(parsimony_term)

    return loss_val
end

# Score an equation
function eval_cost(
    dataset::Dataset{T,L},
    member,
    options::AbstractOptions;
    complexity::Union{Int,Nothing}=nothing,
    eval_context=nothing,
    kws...,
)::Tuple{L,L} where {T<:DATA_TYPE,L<:LOSS_TYPE}
    eval_context = _process_eval_options(eval_context, kws, :eval_cost)
    kws = Base.structdiff((; kws...), (; eval_options=nothing))
    isempty(kws) || Base.kwerr(kws, eval_cost, dataset, member, options)
    result_loss = eval_loss(get_tree_from_member(member), dataset, options; eval_context)
    cost = loss_to_cost(
        result_loss,
        dataset.use_baseline,
        dataset.baseline_loss,
        member,
        options,
        complexity,
    )
    return cost, result_loss
end

# Deprecated form
function score_func end

"""
    update_baseline_loss!(dataset::Dataset{T,L}, options::AbstractOptions) where {T<:DATA_TYPE,L<:LOSS_TYPE}

Set the baseline loss of the dataset to the loss of predicting `dataset.avg_y` everywhere,
using the loss function specified in `options`.

If there is no average, or if a custom loss needs an expression that combines several
subexpressions, the baseline is the loss of an expression initialized with `init_value(T)`.
"""
function update_baseline_loss!(
    dataset::Dataset{T,L}, options::AbstractOptions
) where {T<:DATA_TYPE,L<:LOSS_TYPE}
    (; avg_y) = dataset
    has_custom_loss =
        !isnothing(options.loss_function) || !isnothing(options.loss_function_expression)
    baseline_loss = if isnothing(avg_y) || has_custom_loss
        # A constant `Expression` predicts its value. Other types, such as templates,
        # combine subexpressions, so a constant in each one can predict anything.
        predicts_value = !isnothing(avg_y) && options.expression_type <: Expression
        value = predicts_value ? avg_y : init_value(T)
        eval_loss(create_expression(value, options, dataset), dataset, options)
    else
        _prediction_loss(fill(avg_y, dataset.n), dataset, options)
    end
    if isfinite(baseline_loss)
        dataset.baseline_loss = baseline_loss
        dataset.use_baseline = true
    else
        dataset.baseline_loss = one(L)
        dataset.use_baseline = false
    end
    return nothing
end

function dimensional_regularization(
    tree::Union{AbstractExpression{T},AbstractExpressionNode{T}},
    dataset::Dataset{T,L},
    options::AbstractOptions,
) where {T<:DATA_TYPE,L<:LOSS_TYPE}
    if !violates_dimensional_constraints(tree, dataset, options)
        return zero(L)
    end
    return convert(L, something(options.dimensional_constraint_penalty, 1000))
end

end
