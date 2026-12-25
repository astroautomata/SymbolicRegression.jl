@testitem "Logged pareto_volume increases exactly when the Pareto front improves" begin
    using SymbolicRegression
    using SymbolicRegression: calculate_pareto_frontier
    using SymbolicRegression.LoggingModule: _log_scalars
    using Random: MersenneTwister

    function logged_volume(best_losses, dataset, options)
        hof = HallOfFame(options, dataset)
        for (size, loss) in enumerate(best_losses)
            isfinite(loss) || continue
            hof.members[size].loss = loss
            hof.exists[size] = true
        end
        # The logger measures complexity from the tree, so build one of each size.
        for size in eachindex(best_losses)
            tree = Node{Float64}(; feature=1)
            for _ in 2:size
                tree = Node(1, tree)
            end
            hof.members[size].tree = Expression(
                tree; operators=nothing, variable_names=nothing
            )
        end
        front = [
            (compute_complexity(m, options), m.loss) for m in calculate_pareto_frontier(hof)
        ]
        scalars = _log_scalars(;
            pops=Population[], hall_of_fame=hof, dataset=dataset, options=options
        )
        return scalars["summaries"]["pareto_volume"], front
    end

    maxsize = 8
    X = reshape(collect(1.0:10.0), 1, :)
    rng = MersenneTwister(0)

    for loss_scale in (:log, :linear)
        options = Options(; unary_operators=[cos], maxsize, loss_scale, save_to_file=false)
        dataset = Dataset(X, X[1, :])
        SymbolicRegression.update_baseline_loss!(dataset, options)
        baseline = dataset.baseline_loss
        volume(losses) = first(logged_volume(losses, dataset, options))

        front = [4.0, Inf, 2.0, Inf, 1.9, Inf, 0.5, Inf]
        improve(i, loss) = [j == i ? loss : front[j] for j in 1:maxsize]

        @test volume(fill(Inf, maxsize)) == 0
        @test volume(front) > 0
        # Simplest equation, which has the worst loss on the front
        @test volume(improve(1, 3.0)) > volume(front)
        # Equation above the line joining its neighbors
        @test volume(improve(5, 1.8)) > volume(front)
        # New equation at an empty complexity
        @test volume(improve(8, 0.4)) > volume(front)
        # Dominated equation
        @test volume(improve(6, 1.95)) == volume(front)
        # Equation worse than the baseline
        @test volume(improve(1, 1e6 * baseline)) < volume(improve(1, 1e5 * baseline))

        for _ in 1:20
            losses = fill(Inf, maxsize)
            old_volume, old_front = logged_volume(losses, dataset, options)
            for _ in 1:50
                size = rand(rng, 1:maxsize)
                new_loss = if loss_scale == :log
                    baseline * 10^(2 * randn(rng))
                else
                    baseline + 1000 * randn(rng)
                end
                losses[size] = min(losses[size], new_loss)
                new_volume, new_front = logged_volume(losses, dataset, options)
                if new_front == old_front
                    @test new_volume == old_volume
                else
                    @test new_volume > old_volume
                end
                old_volume, old_front = new_volume, new_front
            end
        end
    end
end

@testitem "pareto_volume is the area of the staircase below the front" begin
    using SymbolicRegression.LoggingModule: pareto_volume

    # Height log10(1 + 9) at complexities 1 to 9, then log10(1 + 99) at 10 to 99
    @test pareto_volume([1.0, 1 / 11], [1, 10], 99, 9.0, false) ≈ 9 * 1 + 90 * 2
    # Units of the loss do not matter
    @test pareto_volume([1e-6, 1e-6 / 11], [1, 10], 99, 9e-6, false) ≈ 189
    # Perfect fits and a zero baseline stay finite
    @test isfinite(pareto_volume([0.0], [1], 10, 9.0, false))
    @test isfinite(pareto_volume([0.0], [1], 10, 0.0, false))
    # Baselines outside the range of Float64
    for baseline in (big"1e-400", big"1e400")
        @test pareto_volume([baseline / 9], [1], 10, baseline, false) ≈ 10
        @test isfinite(pareto_volume([big"0.0"], [1], 10, baseline, false))
    end
    # Far below the baseline, linear heights approach baseline - loss
    @test pareto_volume([-1e6], [1], 9, 0.0, true) ≈ 9e6
end
