@testitem "Evolution compares costs on the current dataset" begin
    using SymbolicRegression
    using SymbolicRegression:
        AbstractPlugin,
        Dataset,
        MutationEvent,
        MutationResult,
        SubDataset,
        best_of_sample,
        eval_cost,
        init_plugin_states,
        optimize_and_simplify_population
    using DynamicExpressions: get_tree
    using Random: seed!

    struct IdentityEvalMutation <: AbstractMutation end
    function SymbolicRegression.mutate!(
        tree, member, ::IdentityEvalMutation, options; kws...
    )
        return MutationResult{typeof(tree),typeof(member)}(; tree=copy(tree))
    end

    mutable struct CostChecks <: AbstractPlugin
        sampled::Vector{Tuple{PopMember,Float64}}
        mutations::Int
        cycles::Int
    end
    CostChecks() = CostChecks(Tuple{PopMember,Float64}[], 0, 0)

    function SymbolicRegression.tournament_cost_multiplier(
        _, checks::CostChecks, member, options
    )
        push!(checks.sampled, (member, member.cost))
        return 1.0
    end
    function SymbolicRegression.on_mutation_end!(
        _,
        checks::CostChecks,
        ::IdentityEvalMutation,
        event::MutationEvent,
        dataset,
        options,
    )
        checks.mutations += 1
        @test event.before_cost == event.after_cost
        @test event.before_loss == event.after_loss
        return nothing
    end
    function SymbolicRegression.on_cycle_end!(
        _, checks::CostChecks, pop, dataset, hof, options
    )
        checks.cycles += 1
        @test !isempty(checks.sampled)
        for (member, cost) in checks.sampled
            @test cost == first(eval_cost(dataset, member, options))
        end
        empty!(checks.sampled)
        for member in pop.members
            @test (member.cost, member.loss) == eval_cost(dataset, member, options)
        end
        return nothing
    end

    function cycle_options(mutation; kws...)
        return Options(;
            binary_operators=(+, *),
            default_plugins=(),
            default_mutations=(),
            mutations=(mutation => 1.0,),
            tournament_selection_n=3,
            tournament_selection_p=1.0,
            crossover_probability=0.0,
            deterministic=true,
            should_simplify=false,
            should_optimize_constants=false,
            kws...,
        )
    end
    dataset = Dataset(zeros(1, 8), [2.0^i for i in 0:7])
    function constants(options)
        return Population([
            PopMember(dataset, Node(Float64; val), options; deterministic=true) for
            val in (0.0, 1.0, 2.0)
        ])
    end
    function check_restored(pop, options)
        pop, _ = optimize_and_simplify_population(
            dataset, pop, options, options.maxsize, nothing
        )
        for member in pop.members
            @test (member.cost, member.loss) == eval_cost(dataset, member, options)
            @test isfinite(member.cost) && isfinite(member.loss)
        end
    end

    seed!(784)
    @testset "batching=$batching, mutation=$mutation" for batching in (false, true),
        mutation in (IdentityEvalMutation(), DoNothingMutation())

        checks = CostChecks()
        options = cycle_options(mutation; plugins=(checks,), batching, batch_size=2)
        pop = constants(options)
        plugin_states = init_plugin_states(options, dataset)
        pop, _, evaluations = s_r_cycle(
            dataset, pop, 2, options.maxsize; options, trace=nothing, plugin_states
        )
        @test checks.cycles == 2
        if mutation isa IdentityEvalMutation
            @test checks.mutations == 2
        else
            @test evaluations == (batching ? pop.n * (2 / 8) : 0.0)
        end
        check_restored(pop, options)
    end

    @testset "NaN batch scores cannot win" begin
        function loss_function(tree, data, options)
            tree.val == 0.0 && return data isa SubDataset ? NaN : 0.1
            return tree.val
        end
        options = cycle_options(
            DoNothingMutation(); batching=true, batch_size=2, loss_function
        )
        oldest, middle, newest = [
            PopMember(dataset, Node(Float64; val), options; deterministic=true) for
            val in (2.0, 1.0, 0.0)
        ]
        pop = Population([newest, middle, oldest])
        plugin_states = init_plugin_states(options, dataset)
        pop, best, _ = s_r_cycle(
            dataset, pop, 1, options.maxsize; options, trace=nothing, plugin_states
        )
        @test all(m -> !isnan(m.cost) && !isnan(m.loss), pop.members)
        @test (pop.members[1].cost, pop.members[1].loss) == (Inf, Inf)
        @test best.exists[1]
        @test get_tree(best.members[1].tree).val == 1.0
        @test get_tree(best_of_sample(pop, options; plugin_states).tree).val == 1.0
        check_restored(pop, options)
    end

    @testset "No rescore for $ncycles cycles and batch size $batch_size" for (
        ncycles, batch_size
    ) in (
        (0, 2), (1, 8)
    )
        options = cycle_options(DoNothingMutation(); batching=true, batch_size)
        pop, _, evaluations = s_r_cycle(
            dataset,
            constants(options),
            ncycles,
            options.maxsize;
            options,
            trace=nothing,
            plugin_states=(),
        )
        @test evaluations == 0.0
        for member in pop.members
            @test (member.cost, member.loss) == eval_cost(dataset, member, options)
        end
    end

    @testset "Backsolve uses batch costs" begin
        checks = CostChecks()
        options = cycle_options(
            BacksolveMutation(); plugins=(checks,), batching=true, batch_size=12
        )
        x = collect(1.0:24.0)
        data = Dataset(reshape(x, 1, :), 3 .* x .+ 1)
        pop = Population([
            PopMember(
                data,
                Node(1, Node(Float64; feature=1), Node(Float64; val)),
                options;
                deterministic=true,
            ) for val in (0.0, 1.0, 2.0)
        ])
        plugin_states = init_plugin_states(options, data)
        s_r_cycle(data, pop, 1, options.maxsize; options, trace=nothing, plugin_states)
        @test checks.cycles == 1
    end
end
