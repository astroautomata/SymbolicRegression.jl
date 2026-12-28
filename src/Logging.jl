module LoggingModule

using Base: AbstractLogger
using Logging: Logging as LG
using DynamicExpressions: string_tree

using ..UtilsModule: @ignore
using ..CoreModule: AbstractOptions, Dataset
using ..PopulationModule: Population
using ..HallOfFameModule: HallOfFame
using ..ComplexityModule: compute_complexity
using ..HallOfFameModule: calculate_pareto_frontier
using ..SearchUtilsModule: AbstractSearchState, AbstractRuntimeOptions

import ..SearchUtilsModule: logging_callback!

"""
    AbstractSRLogger <: AbstractLogger

Abstract type for symbolic regression loggers. Subtypes must implement:

- `get_logger(logger)`: Return the underlying logger
- `logging_callback!(logger; kws...)`: Callback function for logging.
    Called once after each completed search cycle, including the globally terminal
    cycle, with the current state, datasets, runtime options, and options. If you wish
    to reduce the logging frequency, you can increment and monitor a counter within
    this function.
"""
abstract type AbstractSRLogger <: AbstractLogger end

"""
    SRLogger(logger::AbstractLogger; log_interval::Int=100)

A logger for symbolic regression that wraps another logger.

# Arguments
- `logger`: The base logger to wrap
- `log_interval`: Number of steps between intermediate logging events. Default is 100.
    Positive intervals always emit the normally completed terminal state, even when it
    does not align with the interval. Nonpositive intervals disable logging.
"""
Base.@kwdef struct SRLogger{L<:AbstractLogger} <: AbstractSRLogger
    logger::L
    log_interval::Int = 100
    _log_step::Base.RefValue{Int} = Base.RefValue(0)
end
SRLogger(logger::AbstractLogger; kws...) = SRLogger(; logger, kws...)

function get_logger(logger::SRLogger)
    return logger.logger
end
function should_log(logger::SRLogger)
    return logger.log_interval > 0 && logger._log_step[] % logger.log_interval == 0
end
function increment_log_step!(logger::SRLogger)
    logger._log_step[] += 1
    return nothing
end

function LG.with_logger(f::Function, logger::AbstractSRLogger)
    return LG.with_logger(f, get_logger(logger))
end

"""
    logging_callback!(logger::AbstractSRLogger; kws...)

Default logging callback for SymbolicRegression.

For positive `log_interval` values, the normally completed terminal state is always
logged exactly once. Nonpositive intervals disable logging.

To override the default logging behavior, create a new type `MyLogger <: AbstractSRLogger`
and define a method for `SymbolicRegression.logging_callback`.
"""
function logging_callback!(
    logger::AbstractSRLogger;
    @nospecialize(state::AbstractSearchState),
    datasets::AbstractVector{<:Dataset{T,L}},
    @nospecialize(ropt::AbstractRuntimeOptions),
    @nospecialize(options::AbstractOptions),
) where {T,L}
    is_terminal = all(iszero, state.cycles_remaining)
    if should_log(logger) || (logger.log_interval > 0 && is_terminal)
        data = log_payload(logger, state, datasets, options)
        LG.with_logger(logger) do
            @info("search", data = data)
        end
    end
    increment_log_step!(logger)
    return nothing
end

function log_payload(
    logger::AbstractSRLogger,
    @nospecialize(state::AbstractSearchState),
    datasets::AbstractVector{<:Dataset{T,L}},
    @nospecialize(options::AbstractOptions),
) where {T,L}
    d = Ref(Dict{String,Any}())
    for i in eachindex(datasets, state.halls_of_fame)
        out = _log_scalars(;
            pops=state.last_pops[i],
            hall_of_fame=state.halls_of_fame[i],
            dataset=datasets[i],
            options,
        )
        if length(datasets) == 1
            d[] = out
        else
            d[]["output$(i)"] = out
        end
    end
    d[]["num_evals"] = sum(sum, state.num_evals)
    return d[]
end

function _log_scalars(;
    @nospecialize(pops::AbstractVector{<:Population}),
    @nospecialize(hall_of_fame::HallOfFame{T,L}),
    dataset::Dataset{T,L},
    @nospecialize(options::AbstractOptions),
) where {T,L}
    out = Dict{String,Any}()

    #### Population diagnostics
    out["population"] = Dict([
        "complexities" => let
            complexities = Int[]
            for pop in pops, member in pop.members
                push!(complexities, compute_complexity(member, options))
            end
            complexities
        end
    ])

    #### Summaries
    dominating = calculate_pareto_frontier(hall_of_fame)
    trees = [member.tree for member in dominating]
    losses = L[member.loss for member in dominating]
    complexities = Int[compute_complexity(member, options) for member in dominating]

    out["summaries"] = Dict([
        "min_loss" => length(dominating) > 0 ? dominating[end].loss : L(Inf),
        "pareto_volume" => pareto_volume(
            losses,
            complexities,
            options.maxsize,
            dataset.baseline_loss,
            options.loss_scale,
        ),
    ])

    #### Full Pareto front
    out["equations"] = let
        equations = String[
            string_tree(member.tree, options; variable_names=dataset.variable_names) for
            member in dominating
        ]
        Dict([
            "complexity=" * string(complexities[i_eqn]) =>
                Dict("loss" => losses[i_eqn], "equation" => equations[i_eqn]) for
            i_eqn in eachindex(complexities, losses, equations)
        ])
    end
    return out
end

"""
Area between the Pareto front and the baseline loss, for complexities up to `maxsize`.

The height at each complexity is positive and increases as the best loss falls, so
improving the front at any complexity increases the area.
"""
function pareto_volume(
    losses::AbstractVector{L},
    complexities,
    maxsize::Int,
    baseline_loss::L,
    loss_scale::Symbol,
) where {L}
    baseline = convert(promote_type(L, Float64), baseline_loss)
    height = if loss_scale == :log
        # Approximately log10(baseline / loss) below the baseline
        reference = baseline > 0 ? baseline : one(baseline)
        loss -> log1p(inv(loss / reference + eps(L))) / log(10)
    elseif loss_scale == :linear
        # Approximately baseline - loss below the baseline
        loss -> exp(asinh(baseline - loss)) / 2
    else
        throw(ArgumentError("`loss_scale` must be `:log` or `:linear`, got `:$loss_scale`"))
    end

    volume = 0.0
    for i in eachindex(losses, complexities)
        next_complexity = get(complexities, i + 1, maxsize + 1)
        volume += height(losses[i]) * (next_complexity - complexities[i])
    end
    return Float64(volume)
end

end
