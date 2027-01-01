@testitem "SubDataset properties" begin
    using SymbolicRegression
    using SymbolicRegression: batch, SubDataset
    using Random

    # Test basic dataset creation
    X = randn(3, 32)
    y = randn(32)
    weights = randn(32)
    dataset = Dataset(X, y; weights=weights)

    # Test batching with default RNG
    batch_size = 16
    batched = batch(dataset, batch_size)
    @test batched isa SubDataset
    @test size(batched.X, 2) == batch_size
    for prop in (:X, :y, :weights)
        @test typeof(getproperty(batched, prop)) == typeof(getproperty(dataset, prop))
    end
    @test length(batched.y) == batch_size
    @test length(batched.weights) == batch_size
    @test batched.n == batch_size

    # Skip X, y, weights, n which we checked above
    for prop in setdiff(propertynames(batched), (:X, :y, :weights, :n))
        @test getproperty(batched, prop) == getproperty(dataset, prop)
    end

    # Test batching with explicit RNG
    rng = Random.MersenneTwister(42)
    rng2 = Random.MersenneTwister(42)
    batched2 = batch(rng, dataset, batch_size)
    @test batched2 isa SubDataset
    @test size(batched2.X, 2) == batch_size

    @test batch(rng2, dataset, batch_size).X == batched2.X

    # Test batching with different batch sizes
    batched3 = batch(dataset, 8)
    @test size(batched3.X, 2) == 8
    @test length(batched3.y) == 8
    @test length(batched3.weights) == 8

    # Test batching without weights
    dataset_no_weights = Dataset(X, y)
    batched5 = batch(dataset_no_weights, batch_size)
    @test batched5.weights === nothing

    # Test batching without y
    dataset_no_y = Dataset(X, nothing)
    batched6 = batch(dataset_no_y, batch_size)
    @test batched6.y === nothing
end

@testitem "A batch keeps its rows and indices aligned" begin
    using SymbolicRegression
    using SymbolicRegression: SubDataset, batch
    using SymbolicRegression.CoreModule: get_indices

    X = randn(3, 8)
    y = randn(8)
    weights = rand(8)
    dataset = Dataset(X, y; weights)

    for make_batch in (batch, SubDataset)
        indices = [5, 2, 5]
        batched = make_batch(dataset, indices)
        indices .= 1
        @test get_indices(batched) == [5, 2, 5]
        @test batched.X == X[:, [5, 2, 5]]
        @test batched.y == y[[5, 2, 5]]
        @test batched.weights == weights[[5, 2, 5]]
    end
end

@testitem "Custom losses can slice extra data with the batch indices" begin
    using SymbolicRegression
    using SymbolicRegression: batch, eval_loss
    using SymbolicRegression.CoreModule: get_indices

    X = randn(2, 8)
    y = randn(8)
    offset = randn(8)
    dataset = Dataset(X, y; extra=(; offset))
    indices = [7, 1, 4]
    expected = sum(abs2, X[1, indices] .+ offset[indices] .- y[indices])

    function loss_on_batch(tree, data::Dataset, options)
        prediction, _ = eval_tree_array(tree, data.X, options)
        return sum(abs2, prediction .+ data.extra.offset[get_indices(data)] .- data.y)
    end
    function loss_with_idx(tree, data::Dataset, options, idx)
        prediction, _ = eval_tree_array(tree, data.X[:, idx], options)
        return sum(abs2, prediction .+ data.extra.offset[idx] .- data.y[idx])
    end

    for loss_function in (loss_on_batch, loss_with_idx)
        options = Options(; binary_operators=[+], loss_function)
        tree = Node{Float64}(; feature=1)
        @test eval_loss(tree, batch(dataset, indices), options) ≈ expected
    end
end
