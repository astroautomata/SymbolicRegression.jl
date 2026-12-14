@testitem "Evolution compares costs on the cycle dataset" begin
    using SymbolicRegression
    using SymbolicRegression: AbstractPlugin, Dataset, DoNothingMutation, TraceType
    using SymbolicRegression.LossFunctionsModule: eval_cost
    using SymbolicRegression.SingleIterationModule:
        optimize_and_simplify_population, s_r_cycle

    struct CheckCycleCosts <: AbstractPlugin end
    function SymbolicRegression.on_cycle_end!(
        _, ::CheckCycleCosts, population, dataset, _, options
    )
        for member in population.members
            @test (member.cost, member.loss) == eval_cost(dataset, member, options)
        end
        return nothing
    end

    dataset = Dataset(zeros(1, 8), [2.0^i for i in 0:7])
    for batching in (false, true)
        options = Options(;
            batching,
            batch_size=2,
            default_mutations=(),
            mutations=(DoNothingMutation() => 1.0,),
            default_plugins=(),
            plugins=(CheckCycleCosts(),),
            crossover_probability=0.0,
            population_size=3,
            tournament_selection_n=2,
            should_simplify=false,
            should_optimize_constants=false,
            deterministic=true,
        )
        population = Population([
            PopMember(dataset, Node(Float64; val), options; deterministic=true) for
            val in (0.0, 1.0, 2.0)
        ])
        trace = TraceType()
        population, _, evaluations = s_r_cycle(
            dataset,
            population,
            2,
            options.maxsize;
            options,
            trace,
            plugin_states=(nothing,),
        )
        @test evaluations == (batching ? 0.75 : 0.0)

        population, _ = optimize_and_simplify_population(
            dataset, population, options, options.maxsize, trace
        )
        for member in population.members
            @test (member.cost, member.loss) == eval_cost(dataset, member, options)
        end
    end
end
