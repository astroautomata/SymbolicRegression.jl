using SymbolicRegression
using DynamicExpressions: Node, OperatorEnum
using SymbolicRegression.EvaluateInverseModule: eval_inverse_tree_array_masked
using SymbolicRegression.InverseFunctionsModule: FitExcept, InverseFunctions

quad(a, b, c, d) = (a - b) + c + d
function InverseFunctions.inverse(f::FitExcept{1,typeof(quad)})
    _, b, c, d = f.args
    isfinite(c) || return InverseFunctions.NoInverse(f)
    return y -> y + b - c - d
end

children = ntuple(i -> Node{Float64,4}(; feature=i), 4)
tree = Node{Float64,4}(; op=1, children)
operators = OperatorEnum(4 => (quad,))
X = [2.0 2.0; 3.0 3.0; 5.0 NaN; 7.0 7.0]
one_row = eval_inverse_tree_array_masked(tree, X[:, 1:1], operators, children[1], [17.0])
both_rows = eval_inverse_tree_array_masked(tree, X, operators, children[1], [17.0, 17.0])
println("one row: ", one_row)
println("both rows: ", both_rows)
@assert one_row == ([8.0], [true])
@assert both_rows == ([8.0, 17.0], [false, false])
println("REPRODUCED einv-row-completeness")
