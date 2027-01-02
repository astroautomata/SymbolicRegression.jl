module ComposableExpressionModule

using DispatchDoctor: @unstable
using Compat: Fix
using DynamicExpressions:
    AbstractExpression,
    Expression,
    AbstractExpressionNode,
    AbstractOperatorEnum,
    Metadata,
    EvalContext,
    constructorof,
    get_metadata,
    eval_tree_array,
    set_node!,
    get_contents,
    with_contents,
    DynamicExpressions as DE
using DynamicExpressions.InterfacesModule:
    ExpressionInterface, Interfaces, @implements, all_ei_methods_except, Arguments
using DynamicExpressions.ValueInterfaceModule: is_valid_array

using ..ConstantOptimizationModule: ConstantOptimizationModule as CO
using ..CoreModule: get_safe_op
using ..InterfaceDynamicExpressionsModule: _process_eval_options

abstract type AbstractComposableExpression{T,N} <: AbstractExpression{T,N} end

"""
    ComposableExpression{T,N,D} <: AbstractComposableExpression{T,N} <: AbstractExpression{T,N}

A symbolic expression representing a mathematical formula as an expression tree (`tree::N`) with associated metadata (`metadata::Metadata{D}`). Used to construct and manipulate expressions in symbolic regression tasks.

Example:

Create variables `x1` and `x2`, and build an expression `f = x1 * sin(x2)`:

```julia
operators = OperatorEnum(; binary_operators=(+, *, /, -), unary_operators=(sin, cos))
variable_names = ["x1", "x2"]
x1 = ComposableExpression(Node(Float64; feature=1); operators, variable_names)
x2 = ComposableExpression(Node(Float64; feature=2); operators, variable_names)
f = x1 * sin(x2)
# ^This now references the first and second arguments of things passed to it:

f(x1, x1) # == x1 * sin(x1)
f(randn(5), randn(5)) # == randn(5) .* sin.(randn(5))

# You can even pass it to itself:
f(f, f) # == (x1 * sin(x2)) * sin((x1 * sin(x2)))
```
"""
struct ComposableExpression{
    T,
    N<:AbstractExpressionNode{T},
    D<:@NamedTuple{
        operators::O, variable_names::V, eval_context::E
    } where {O<:AbstractOperatorEnum,V,E<:Union{Nothing,EvalContext}},
} <: AbstractComposableExpression{T,N}
    tree::N
    metadata::Metadata{D}
end

@inline function ComposableExpression(
    tree::AbstractExpressionNode{T};
    operators::Union{AbstractOperatorEnum,Nothing}=nothing,
    variable_names::Union{AbstractVector{<:AbstractString},Nothing}=nothing,
    eval_context::Union{Nothing,EvalContext}=nothing,
    kws...,
) where {T}
    all(Base.Fix2(===, :eval_options), keys(kws)) ||
        throw(ArgumentError("Invalid keyword argument(s): $(keys(kws))"))
    eval_context = _process_eval_options(eval_context, kws, :ComposableExpression)
    if eval_context !== nothing && eval_context.buffer !== nothing
        throw(
            ArgumentError(
                "ComposableExpression metadata cannot contain an evaluation buffer."
            ),
        )
    end
    d = (; operators, variable_names, eval_context)
    return ComposableExpression(tree, Metadata(d))
end

@unstable DE.constructorof(::Type{<:ComposableExpression}) = ComposableExpression

DE.get_metadata(ex::AbstractComposableExpression) = ex.metadata
DE.get_contents(ex::AbstractComposableExpression) = ex.tree
DE.get_tree(ex::AbstractComposableExpression) = ex.tree

function DE.get_operators(
    ex::AbstractComposableExpression, operators::Union{AbstractOperatorEnum,Nothing}=nothing
)
    return @something(operators, DE.get_metadata(ex).operators)
end
function DE.get_variable_names(
    ex::AbstractComposableExpression,
    variable_names::Union{Nothing,AbstractVector{<:AbstractString}}=nothing,
)
    return @something(variable_names, DE.get_metadata(ex).variable_names, Some(nothing))
end

function DE.get_scalar_constants(ex::AbstractComposableExpression)
    return DE.get_scalar_constants(DE.get_contents(ex))
end
function DE.set_scalar_constants!(ex::AbstractComposableExpression, constants, refs)
    return DE.set_scalar_constants!(DE.get_contents(ex), constants, refs)
end

function Base.copy(ex::ComposableExpression; kws...)
    return ComposableExpression(
        copy(DE.get_contents(ex); kws...), copy(DE.get_metadata(ex))
    )
end

function Base.convert(::Type{E}, ex::AbstractComposableExpression) where {E<:Expression}
    return constructorof(E)(get_contents(ex), get_metadata(ex))
end

for name in (:combine_operators!, :simplify_tree!)
    @eval function DE.$name(
        ex::AbstractComposableExpression{T,N},
        operators::Union{AbstractOperatorEnum,Nothing}=nothing,
    ) where {T,N}
        inner_ex = DE.$name(convert(Expression, ex), operators)
        return with_contents(ex, inner_ex)
    end
end

function DE.count_scalar_constants(ex::AbstractComposableExpression)
    return DE.count_scalar_constants(convert(Expression, ex))
end
function CO.get_optimizable_parameters(ex::ComposableExpression, _options)
    return DE.get_scalar_constants(ex)
end
function CO.set_optimizable_parameters!(ex::ComposableExpression, x, refs)
    return DE.set_scalar_constants!(ex, x, refs)
end
function CO.extract_optimizable_gradient(grad, ex::ComposableExpression, _refs)
    grad isa ComposableExpression && return first(DE.get_scalar_constants(grad))
    return DE.extract_gradient(grad, ex)
end

function DE.allocate_container(
    prototype::ComposableExpression, n::Union{Nothing,Integer}=nothing
)
    return (; tree=DE.allocate_container(get_contents(prototype), n))
end
function DE.copy_into!(dest::NamedTuple, src::ComposableExpression)
    new_tree = DE.copy_into!(dest.tree, get_contents(src))
    return with_contents(src, new_tree)
end

@implements(
    ExpressionInterface{all_ei_methods_except(())}, ComposableExpression, [Arguments()]
)

"""
    ValidVector{A<:AbstractVector}

A wrapper for an AbstractVector paired with a validity flag (valid::Bool).
It represents a vector along with a boolean indicating whether the data is valid.
This is useful in computations where certain operations might produce invalid data
(e.g., division by zero), allowing the validity to propagate through calculations.
Operations on `ValidVector` instances automatically handle the valid flag: if all
operands are valid, the result is valid; if any operand is invalid, the result is
marked invalid.

You will need to work with this to do highly custom operations with
`ComposableExpression` and `TemplateExpression`.

# Fields:

- `x::A`: The vector data.
- `valid::Bool`: Indicates if the data is valid.
"""
struct ValidVector{A<:AbstractVector}
    x::A
    valid::Bool
end
ValidVector(x::Tuple{Vararg{Any,2}}) = ValidVector(x...)

function get_eval_context(ex::AbstractComposableExpression)
    return @something(get_metadata(ex).eval_context, EvalContext())
end
function (ex::AbstractComposableExpression)(x)
    return error("ComposableExpression does not support input of type $(typeof(x))")
end
function (ex::AbstractComposableExpression)(
    x::AbstractVector, _xs::Vararg{AbstractVector,N}
) where {N}
    __xs = (x, _xs...)
    # Wrap it up for the recursive call
    xs = map(Base.Fix2(ValidVector, true), __xs)
    result = ex(xs...)
    # Unwrap it
    if _is_valid(result)
        return _get_value(result)
    else
        return _invalidate(_get_value(result))
    end
end
_invalidate(x::AbstractArray{<:Number}) = x .* _invalid_value(eltype(x))
_invalidate(x::AbstractArray) = fill!(similar(x), _invalid_value(eltype(x)))

_invalid_value(::Type{T}) where {T} = DE.invalid_value(T)
# `DE.invalid_value` does not cover other reals, such as dual numbers.
_invalid_value(::Type{T}) where {T<:Real} = convert(T, NaN)
# Method for all-Number arguments (scalars)
function (ex::AbstractComposableExpression)(x::Number, _xs::Vararg{Number,N}) where {N}
    xs = (x, _xs...)

    vectors = ntuple(i -> ValidVector([float(xs[i])], true), length(xs))
    return only(_get_value(ex(vectors...)))
end

function (ex::AbstractComposableExpression)(
    x::Union{ValidVector,Number}, _xs::Vararg{Union{ValidVector,Number},N}
) where {N}
    xs = (x, _xs...)
    sample_vector =
        let first_valid_vector_idx = findfirst(arg -> arg isa ValidVector, xs)::Int
            xs[first_valid_vector_idx]::ValidVector
        end

    # Convert Numbers to ValidVectors based on first ValidVector's size
    valid_args = ntuple(length(xs)) do i
        arg = xs[i]
        if arg isa ValidVector
            arg
        else
            # Convert Number to ValidVector with repeated values
            filled_array = similar(sample_vector.x)
            fill!(filled_array, arg)
            ValidVector(filled_array, true)
        end
    end

    if all(_is_valid, valid_args)
        X = stack(map(_get_value, valid_args); dims=1)
        eval_context = get_eval_context(ex)
        return ValidVector(eval_tree_array(ex, X; eval_context=eval_context))
    else
        return ValidVector(_get_value(first(valid_args)), false)
    end
end
function (ex::AbstractComposableExpression{T})() where {T}
    X = Matrix{T}(undef, 0, 1)  # Value is irrelevant as it won't be used
    # TODO: We force avoid the eval_context here,
    #       to get a faster constant evaluation result...
    #       but not sure if this is a good idea.
    out, complete = eval_tree_array(ex, X)  # TODO: The valid is not used; not sure how to incorporate
    y = only(out)
    return complete ? y::T : _invalid_value(T)::T
end

function (ex::AbstractComposableExpression)(
    x::AbstractComposableExpression, _xs::Vararg{AbstractComposableExpression,N}
) where {N}
    xs = (x, _xs...)
    # To do this, we basically want to put the tree of x
    # into the position of variable 1, and so on!
    tree = copy(get_contents(ex))
    xs_trees = map(get_contents, xs)
    # TODO: This is a bit dangerous, no? We are assuming
    # that `foreach` won't try to go down the copied trees
    foreach(tree) do node
        if node.degree == 0 && !node.constant
            set_node!(node, copy(xs_trees[node.feature]))
        end
    end
    return with_contents(ex, tree)
end

# TODO: More methods for passing simple numbers to ComposableExpression (in combination with other inputs as well)

# Basically we want to vectorize every single operation on ValidVector,
# so that the user can use it easily.

function _apply_operator_values(op::F, vx::Vararg{Any,N}) where {F<:Function,N}
    safe_op = get_safe_op(op)
    result = safe_op.(vx...)
    return ValidVector(result, is_valid_array(result))
end

function _apply_operator(op::F, x::Vararg{Any,N}) where {F<:Function,N}
    vx = map(_get_value, x)
    return _apply_operator_values(op, vx...)
end

function _apply_operator(op::F, x::ValidVector, y::Number) where {F<:Function}
    return _apply_operator_values(op, x.x, y)
end

function _apply_operator(op::F, x::Number, y::ValidVector) where {F<:Function}
    return _apply_operator_values(op, x, y.x)
end

function apply_operator(op::F, x::Vararg{Any,N}) where {F<:Function,N}
    if all(_is_valid, x)
        return _apply_operator(op, x...)
    else
        example_vector = something(
            map(xi -> xi isa ValidVector ? xi : nothing, x)...
        )::ValidVector
        expected_return_type = Base.promote_op(
            _apply_operator, typeof(op), map(typeof, x)...
        )
        if expected_return_type !== Union{} &&
            expected_return_type <: ValidVector{<:AbstractArray}
            return ValidVector(
                _match_eltype(expected_return_type, example_vector.x), false
            )::expected_return_type
        else
            return ValidVector(example_vector.x, false)
        end
    end
end
_is_valid(x::ValidVector) = x.valid
_is_valid(x) = true
_get_value(x::ValidVector) = x.x
_get_value(x) = x
function _match_eltype(
    ::Type{<:ValidVector{<:AbstractArray{T1}}}, x::AbstractArray{T2}
) where {T1,T2}
    if T1 == T2
        return x
    else
        return Base.Fix1(convert, T1).(x)
    end
end

struct ValidVectorMixError <: Exception end
struct ValidVectorAccessError <: Exception end

function Base.showerror(io::IO, ::ValidVectorMixError)
    return print(
        io,
        """
ValidVectorMixError: Cannot mix ValidVector with regular Vector.

ValidVector handles validity checks, auto-vectorization, and batching in template expressions.
The .valid field tracks whether any upstream computation failed (false = failed, true = valid).

Wrap your vectors in ValidVector:

    ```julia
    valid_ar1 = ValidVector(ar1, all(isfinite, ar1))
    valid_ar1 + valid_ar2
    ```

Alternatively, you can access the vector from a ValidVector with `my_validvector.x`,
but you must be sure to propagate the `.valid` field. For example:

    ```julia
    out = ar1 .+ valid_ar2.x
    ValidVector(out, all(isfinite, out) && valid_ar2.valid)
    ```

""",
    )
end

function Base.showerror(io::IO, ::ValidVectorAccessError)
    return print(
        io,
        """
ValidVectorAccessError: ValidVector doesn't support direct array operations.

Use .x for data and .valid for validity:

    ```julia
    valid_ar.x[1]        # indexing
    length(valid_ar.x)   # length
    valid_ar.valid       # check validity (false = any upstream computation failed)
    ```

ValidVector handles validity/batching automatically in template expressions.""",
    )
end

#! format: off
# First, binary operators:
for op in (
    :*, :/, :+, :-, :^, :÷, :mod, :log,
    :atan, :atand, :copysign, :flipsign,
    :&, :|, :⊻, ://, :\, :rem,
    :(>), :(<), :(>=), :(<=), :max, :min
)
    @eval begin
        Base.$(op)(x::ValidVector, y::ValidVector) = apply_operator(Base.$(op), x, y)
        Base.$(op)(x::ValidVector, y::Number) = apply_operator(Base.$(op), x, y)
        Base.$(op)(x::Number, y::ValidVector) = apply_operator(Base.$(op), x, y)

        Base.$(op)(::ValidVector, ::AbstractVector) = throw(ValidVectorMixError())
        Base.$(op)(::AbstractVector, ::ValidVector) = throw(ValidVectorMixError())
    end
end
function Base.literal_pow(::typeof(^), x::ValidVector, ::Val{p}) where {p}
    return apply_operator(Fix{1}(Fix{3}(Base.literal_pow, Val(p)), ^), x)
end

for op in (
    :sin, :cos, :tan, :sinh, :cosh, :tanh, :asin, :acos, :atan,
    :asinh, :acosh, :atanh, :sec, :csc, :cot, :asec, :acsc, :acot, :sech, :csch,
    :coth, :asech, :acsch, :acoth, :sinc, :cosc, :cosd, :cotd, :cscd, :secd,
    :sinpi, :cospi, :sind, :tand, :acosd, :acotd, :acscd, :asecd, :asind,
    :log, :log2, :log10, :log1p, :exp, :exp2, :exp10, :expm1, :frexp, :exponent,
    :float, :abs, :real, :imag, :conj, :unsigned,
    :nextfloat, :prevfloat, :transpose, :significand,
    :modf, :rem, :floor, :ceil, :round, :trunc,
    :inv, :sqrt, :cbrt, :abs2, :angle, :factorial,
    :(!), :-, :+, :sign, :identity,
)
    @eval Base.$(op)(x::ValidVector) = apply_operator(Base.$(op), x)
end
#! format: on

Base.length(::ValidVector) = throw(ValidVectorAccessError())
Base.push!(::ValidVector, ::Any) = throw(ValidVectorAccessError())
for op in (:getindex, :size, :append!, :setindex!)
    @eval Base.$(op)(::ValidVector, ::Any...) = throw(ValidVectorAccessError())
end

# TODO: Support for 3-ary operators

end
