using SymbolicRegression
using SymbolicRegression: Dataset, test_dataset_configuration

X = reshape([1.0, 2.0, 3.0], 1, :)
y = [2.0, 4.0, 6.0]
dataset = Dataset(X, y; weights=[1.0])
options = Options(; binary_operators=[+])
result = test_dataset_configuration(dataset, options, 0)
@assert dataset.n == 3 && length(dataset.weights) == 1
@assert dataset.avg_y == 12.0
@assert result === nothing

err = try
    Dataset(X, y; weights=[1.0, 1.0])
    nothing
catch e
    e
end
@assert err isa DimensionMismatch
println("Dataset rejected n=3 with two weights: ", typeof(err))
println(
    "test_dataset_configuration accepted n=3 with one weight; expected dimension rejection"
)
println("REPRODUCED cfg-weights-shape")
println("REPRODUCED cfg-dataset-acceptance")
