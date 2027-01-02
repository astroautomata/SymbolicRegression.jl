@testitem "Test tournament selection" begin
    println("Testing whether tournament_selection_p works.")
    using SymbolicRegression
    using DynamicExpressions: with_type_parameters, @parse_expression
    using Test
    include(joinpath(@__DIR__, "..", "..", "test_params.jl"))

    n = 10

    options = Options(;
        default_params...,
        binary_operators=(+, -, *, /),
        unary_operators=(cos, sin),
        tournament_selection_p=0.999,
        tournament_selection_n=n,
    )

    for reverse in [false, true]
        T = Float32
        dataset = Dataset(zeros(T, 1, n), zeros(T, n))
        plugin_states = SymbolicRegression.init_plugin_states(options, dataset)

        # Generate members with scores from 0 to 1:
        members = [
            let
                ex = @parse_expression(
                    x1 * 3.2, operators = options.operators, variable_names = [:x1],
                )
                cost = Float32(i - 1) / (n - 1)
                if reverse
                    cost = 1 - cost
                end
                test_loss = 1.0f0  # (arbitrary for this test)
                PopMember(ex, cost, test_loss, options; deterministic=false)
            end for i in 1:n
        ]

        pop = Population(members)

        best_pop_member = [
            SymbolicRegression.best_of_sample(pop, options; plugin_states).cost for
            j in 1:100
        ]

        mean_value = sum(best_pop_member) / length(best_pop_member)

        # Make sure average cost is small
        @test mean_value < 0.1
    end

    println("Passed.")
end

@testitem "Tournament selection handles Inf and NaN costs" begin
    using SymbolicRegression
    using SymbolicRegression.PopulationModule:
        _best_of_sample, get_tournament_selection_weights, StatsBase
    using Random

    options = Options(;
        default_plugins=(), tournament_selection_p=0.5, tournament_selection_n=4
    )
    dataset = Dataset([1.0 2.0], [1.0, 2.0])
    members = map([NaN, Inf, 1.0, 1.0]) do cost
        member = PopMember(dataset, Node{Float64}(; feature=1), options; deterministic=false)
        member.cost = cost
        return member
    end

    weights = get_tournament_selection_weights(options)
    expected = members[[3, 4, 2, 1]]
    seen = falses(4)
    for seed in 1:256
        Random.seed!(seed)
        place = StatsBase.sample(weights)
        seen[place] && continue
        seen[place] = true
        for idxs in ([1, 2, 3, 4], [2, 1, 3, 4])
            Random.seed!(seed)
            @test _best_of_sample(members, idxs, options; plugin_states=()) ===
                expected[place]
        end
    end
    @test all(seen)
end
