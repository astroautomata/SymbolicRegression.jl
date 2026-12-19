module SymbolicRegressionEnzymeExt

using SymbolicRegression.LossFunctionsModule: eval_loss
using ADTypes: AutoEnzyme
using Enzyme:
    autodiff,
    Reverse,
    ReverseMode,
    Const,
    Duplicated,
    make_zero,
    remake_zero!,
    set_runtime_activity

import SymbolicRegression.ConstantOptimizationModule:
    Evaluator, GradEvaluator, set_optimizable_parameters!, extract_optimizable_gradient

function GradEvaluator(f::F, backend::AE) where {F<:Evaluator,AE<:AutoEnzyme}
    if !isnothing(backend.mode) && !(backend.mode isa ReverseMode)
        throw(
            ArgumentError(
                "Unsupported Enzyme mode `$(backend.mode)`: only reverse modes (`ReverseMode`) are supported.",
            ),
        )
    end
    storage_tree = make_zero(f.tree)
    return GradEvaluator(f, nothing, backend, (; storage_tree))
end

function evaluator(tree, dataset, options, output)
    output[] = eval_loss(tree, dataset, options; regularization=false)
    return nothing
end

with_stacksize(f::F, n) where {F} = fetch(schedule(Task(f, n)))

function (g::GradEvaluator{<:Any,<:AutoEnzyme})(_, G, x::AbstractVector{T}) where {T}
    set_optimizable_parameters!(g.e.tree, x, g.e.refs)
    remake_zero!(g.extra.storage_tree)

    output = [zero(T)]
    doutput = [one(T)]
    mode = isnothing(g.backend.mode) ? set_runtime_activity(Reverse) : g.backend.mode

    with_stacksize(32 * 1024 * 1024) do
        autodiff(
            mode,
            Const(evaluator),
            Duplicated(g.e.tree, g.extra.storage_tree),
            Const(g.e.ctx.dataset),
            Const(g.e.ctx.options),
            Duplicated(output, doutput),
        )
    end

    if G !== nothing
        extracted_gradient = extract_optimizable_gradient(
            g.extra.storage_tree, g.e.tree, g.e.refs
        )
        length(extracted_gradient) == length(G) || throw(
            DimensionMismatch(
                "extracted $(length(extracted_gradient)) parameter gradients for " *
                "an optimization vector of length $(length(G))",
            ),
        )
        G .= extracted_gradient
    end
    return output[]
end

end
