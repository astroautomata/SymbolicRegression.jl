@testitem "The baseline is the loss of predicting the average target" begin
    using SymbolicRegression
    using SymbolicRegression: update_baseline_loss!, eval_cost

    X = Float32[1 2 3 4; 4 3 1 2]
    y = Float32[99, 101, 98, 106]
    weights = Float32[1, 2, 3, 4]
    average = sum(y) / 4
    weighted_average = sum(y .* weights) / 10
    mean_loss = sum(abs2, y .- average) / 4
    weighted_mean_loss = sum(weights .* abs2.(y .- weighted_average)) / 10

    function squared_error(tree, dataset, options)
        prediction, _ = eval_tree_array(tree, dataset.X, options)
        return sum(abs2, prediction .- dataset.y) / dataset.n
    end
    product = @template_spec(expressions = (f, g)) do x1, x2
        f(x1) * g(x2)
    end

    for kws in ((;), (; loss_function=squared_error), (; expression_spec=product))
        options = Options(; binary_operators=[+, *], kws...)
        dataset = Dataset(X, y)
        @test dataset.avg_y ≈ average
        update_baseline_loss!(dataset, options)
        @test dataset.use_baseline
        @test dataset.baseline_loss ≈ mean_loss
    end

    options = Options(; binary_operators=[+, *])
    dataset = Dataset(X, y; weights)
    @test dataset.avg_y ≈ weighted_average
    update_baseline_loss!(dataset, options)
    @test dataset.baseline_loss ≈ weighted_mean_loss

    # Adding a constant to the targets does not change how costs are normalized.
    costs = map((0.0f0, 1000.0f0)) do offset
        shifted = Dataset(X, y .+ offset)
        update_baseline_loss!(shifted, options)
        eval_cost(shifted, Node{Float32}(; val=100.0f0 + offset), options)[1]
    end
    @test costs[1] ≈ costs[2] rtol = 1e-3
end

@testitem "Targets without an average keep the initial-value baseline" begin
    using SymbolicRegression
    using SymbolicRegression: update_baseline_loss!

    X = Float64[1 2; 3 4]
    complex_y = [1.0 + 2.0im, 3.0 - 1.0im]
    vector_y = [(1.0, 2.0), (3.0, 4.0)]

    @test Dataset(X, nothing).avg_y === nothing
    @test Dataset(X, vector_y).avg_y === nothing
    @test Dataset(X, complex_y).avg_y === nothing
    @test Dataset(ComplexF64.(X), complex_y).avg_y ≈ 2.0 + 0.5im

    # An integer type cannot hold a fractional average.
    @test Dataset([1 2], [1, 2], Float64).avg_y === nothing
    @test Dataset([1 2] .+ 0im, [1, 2] .+ 0im, Float64).avg_y === nothing
    @test Dataset([1 2] .// 1, [1, 2] .// 1, Float64).avg_y == 3//2

    first_output(tree, dataset, options) = sum(abs2, first.(dataset.y)) / dataset.n
    dataset = Dataset(X, vector_y)
    update_baseline_loss!(
        dataset, Options(; binary_operators=[+], loss_function=first_output)
    )
    @test dataset.baseline_loss == 5.0
end
