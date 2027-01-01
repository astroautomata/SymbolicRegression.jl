@testitem "Adaptive parsimony keeps the order of costs in tournaments" begin
    using SymbolicRegression
    using SymbolicRegression: AdaptiveParsimonyPlugin, compute_complexity
    using SymbolicRegression: init_plugin_state, tournament_cost_multiplier
    using SymbolicRegression.PopulationModule: _best_of_sample
    using Random: seed!

    plugin = AdaptiveParsimonyPlugin()

    @testset "$L" for L in (Float32, Float64)
        function make_options(p)
            return Options(;
                binary_operators=[+, *],
                plugins=(plugin,),
                default_plugins=(),
                maxsize=10,
                population_size=10,
                tournament_selection_n=2,
                tournament_selection_p=p,
            )
        end
        options = make_options(1.0)
        X = L[1 2 3 4]
        dataset = Dataset(X, vec(X))
        state = init_plugin_state(plugin, options, dataset)
        leaf = Node{L}(; feature=1)
        sum_tree = Node(; op=1, l=leaf, r=leaf)
        function make_member(tree, cost)
            member = PopMember(dataset, tree, options; deterministic=false)
            member.cost = L(cost)
            return member
        end
        function winner(options, members...)
            return _best_of_sample(
                collect(members), [1, 2], options; plugin_states=(state,)
            )
        end

        fill!(state.rss.normalized_frequencies, 0.8)
        worse, better, exact, negative = make_member.(Ref(leaf), (2, 1, 0, -1))
        @test isinf(tournament_cost_multiplier(state, plugin, worse, options))
        @test winner(options, worse, better) === better
        @test winner(options, better, exact) === exact
        @test winner(options, exact, negative) === negative

        # The rarer complexity wins, even though both multipliers are infinite.
        state.rss.normalized_frequencies[compute_complexity(sum_tree, options)] = 0.7
        rarer = make_member(sum_tree, 2)
        @test isinf(tournament_cost_multiplier(state, plugin, rarer, options))
        @test winner(options, better, rarer) === rarer

        # With p = 0.5, first place wins two of every three tournaments.
        seed!(0)
        uncertain = make_options(0.5)
        wins = count(_ -> winner(uncertain, worse, better) === better, 1:3000)
        @test 1850 < wins < 2150
    end
end

@testitem "Tournaments rank penalized costs as their products" begin
    using SymbolicRegression.PopulationModule: _penalized_cost
    using Random: MersenneTwister

    rng = MersenneTwister(0)
    for T in (Float16, Float32, Float64, BigFloat)
        sizes = 10 .^ (6 .* rand(rng, 200) .- 3)
        costs = T.(vcat(0.0, sizes[1:150], .-sizes[151:200]))
        log_multipliers = 20 .* rand(rng, length(costs))
        products = Float64.(costs) .* exp.(log_multipliers)
        @test sortperm(_penalized_cost.(costs, log_multipliers)) == sortperm(products)
    end
    @test isnan(_penalized_cost(NaN32, 1.0))
    @test _penalized_cost(Inf32, 1.0) == Inf
    @test _penalized_cost(0.0f0, 1e6) == 0
end
