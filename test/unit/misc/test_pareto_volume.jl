@testitem "pareto_volume increases when the Pareto front improves" begin
    using SymbolicRegression.LoggingModule: pareto_volume

    for loss_scale in (:log, :linear)
        volume(front...) = pareto_volume(front..., 8, 5.0, loss_scale)
        front = volume([4.0, 2.0, 1.9, 0.5], [1, 3, 5, 7])

        @test volume(Float64[], Int[]) == 0
        # Simplest equation, which has the worst loss on the front
        @test volume([3.0, 2.0, 1.9, 0.5], [1, 3, 5, 7]) > front
        # Equation above the line joining its neighbors
        @test volume([4.0, 2.0, 1.8, 0.5], [1, 3, 5, 7]) > front
        # New equation at an empty complexity
        @test volume([4.0, 2.0, 1.9, 0.5, 0.4], [1, 3, 5, 7, 8]) > front
        # Equation worse than the baseline
        @test 0 < volume([1e6], [1]) < volume([1e5], [1])
    end
end

@testitem "pareto_volume heights" begin
    using SymbolicRegression.LoggingModule: pareto_volume

    # Height log10(1 + 9) at complexities 1 to 9, then log10(1 + 99) at 10 to 99
    @test pareto_volume([1.0, 1 / 11], [1, 10], 99, 9.0, :log) ≈ 9 * 1 + 90 * 2
    # Perfect fits and a zero baseline stay finite
    @test isfinite(pareto_volume([0.0], [1], 10, 9.0, :log))
    @test isfinite(pareto_volume([0.0], [1], 10, 0.0, :log))
    # Baseline outside the range of Float64
    @test pareto_volume([big"1e-400" / 9], [1], 10, big"1e-400", :log) ≈ 10
    # Far below the baseline, linear heights approach baseline - loss
    @test pareto_volume([-1e6], [1], 9, 0.0, :linear) ≈ 9e6

    @test_throws ArgumentError pareto_volume([1.0], [1], 10, 1.0, :sqrt)
end
