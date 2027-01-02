# NOTE: MLJBase-dependent template-expression example is covered by integration/ext/mlj/* tests.
# Keep unit/expressions free of MLJBase dependency.
@testitem "Test ComposableExpression" begin
    using SymbolicRegression: ComposableExpression, Node
    using DynamicExpressions: OperatorEnum

    operators = OperatorEnum(; binary_operators=(+, *, /, -), unary_operators=(sin, cos))
    variable_names = (i -> "x$i").(1:3)
    ex = ComposableExpression(Node(Float64; feature=1); operators, variable_names)
    x = randn(32)
    y = randn(32)

    @test ex(x, y) == x
end

@testitem "Test interface for ComposableExpression" begin
    using SymbolicRegression: ComposableExpression
    using DynamicExpressions.InterfacesModule: Interfaces, ExpressionInterface
    using DynamicExpressions: OperatorEnum

    operators = OperatorEnum(; binary_operators=(+, *, /, -), unary_operators=(sin, cos))
    variable_names = (i -> "x$i").(1:3)
    x1 = ComposableExpression(Node(Float64; feature=1); operators, variable_names)
    x2 = ComposableExpression(Node(Float64; feature=2); operators, variable_names)

    f = x1 * sin(x2)
    g = f(f, f)

    @test string_tree(f) == "x1 * sin(x2)"
    @test string_tree(g) == "(x1 * sin(x2)) * sin(x1 * sin(x2))"

    @test Interfaces.test(ExpressionInterface, ComposableExpression, [f, g])
end

@testitem "Cover other operators" begin
    using SymbolicRegression
    using SymbolicRegression: ComposableExpression, Node
    using DynamicExpressions: OperatorEnum

    operators = OperatorEnum(; binary_operators=(>, >=, <, <=))
    x1 = ComposableExpression(Node(Float64; feature=1); operators)
    x2 = ComposableExpression(Node(Float64; feature=2); operators)

    expr = x1 > x2
    @test string_tree(expr) == "x1 > x2"
    expr = x1 >= x2
    @test string_tree(expr) == "x1 >= x2"
    expr = x1 < x2
    @test string_tree(expr) == "x1 < x2"
    expr = x1 <= x2
    @test string_tree(expr) == "x1 <= x2"
    expr = x1 > 1.0
    @test string_tree(expr) == "x1 > 1.0"
    expr = x1 >= 1.0
end

@testitem "Test error handling" begin
    using SymbolicRegression
    using SymbolicRegression: ComposableExpression, Node, ValidVector
    using DynamicExpressions: OperatorEnum

    operators = OperatorEnum(; binary_operators=(+, *, /, -), unary_operators=(sin, cos))
    variable_names = (i -> "x$i").(1:3)
    ex = ComposableExpression(Node{Float64}(; feature=1); operators, variable_names)

    # Test error for unsupported input type with specific message
    @test_throws "ComposableExpression does not support input of type String" ex(
        "invalid input"
    )

    # Test ValidVector operations with numbers
    x = ValidVector([1.0, 2.0, 3.0], true)
    y = ValidVector([0.0, 2.0, 4.0], true)

    # Test binary operations between ValidVector and Number
    @test (x + 2.0).x ≈ [3.0, 4.0, 5.0]
    @test (2.0 + x).x ≈ [3.0, 4.0, 5.0]
    @test (x * 2.0).x ≈ [2.0, 4.0, 6.0]
    @test (2.0 * x).x ≈ [2.0, 4.0, 6.0]

    # Test comparison operators
    @test (x > y).x ≈ [1.0, 0.0, 0.0]
    @test (x < y).x ≈ [0.0, 0.0, 1.0]
    @test (x >= y).x ≈ [1.0, 1.0, 0.0]
    @test (x <= y).x ≈ [0.0, 1.0, 1.0]
    @test (x > 1.5).x ≈ [0.0, 1.0, 1.0]
    @test (1.5 > x).x ≈ [1.0, 0.0, 0.0]
    @test max(x, y).x ≈ [1.0, 2.0, 4.0]
    @test min(x, y).x ≈ [0.0, 2.0, 3.0]
    @test max(x, 2.0).x ≈ [2.0, 2.0, 3.0]
    @test min(x, 2.0).x ≈ [1.0, 2.0, 2.0]

    # Test unary operations on ValidVector
    @test sin(x).x ≈ sin.([1.0, 2.0, 3.0])
    @test cos(x).x ≈ cos.([1.0, 2.0, 3.0])
    @test atan(x).x ≈ atan.([1.0, 2.0, 3.0])
    @test abs(x).x ≈ [1.0, 2.0, 3.0]
    @test (-x).x ≈ [-1.0, -2.0, -3.0]

    # Test binary atan (atan2)
    @test atan(y, x).x ≈ atan.([0.0, 2.0, 4.0], [1.0, 2.0, 3.0])

    # Test propagation of invalid flag
    invalid_x = ValidVector([1.0, 2.0, 3.0], false)
    @test !((invalid_x + 2.0).valid)
    @test !((2.0 + invalid_x).valid)
    @test !(sin(invalid_x).valid)

    # Test that regular numbers are considered valid
    @test (x + 2).valid
    @test sin(x).valid

    # Test mixed-precision ValidVector-Number operations (natural Julia promotion)
    xf32 = ValidVector(Float32[1.0, 2.0, 3.0], true)
    @test (xf32 * 2.0).x ≈ Float32[2.0, 4.0, 6.0]
    @test eltype((xf32 * 2.0).x) == Float64
    @test (2.0 * xf32).x ≈ Float32[2.0, 4.0, 6.0]
    @test eltype((2.0 * xf32).x) == Float64
    @test (xf32 + 1.0f0).x ≈ Float32[2.0, 3.0, 4.0]
    @test eltype((xf32 + 1.0f0).x) == Float32
end

@testitem "Test validity propagation with NaN" begin
    using SymbolicRegression: ComposableExpression, Node, ValidVector
    using DynamicExpressions: OperatorEnum

    operators = OperatorEnum(; binary_operators=(+, *, /, -), unary_operators=(sin, cos))
    variable_names = (i -> "x$i").(1:3)
    x1 = ComposableExpression(Node{Float64}(; feature=1); operators, variable_names)
    x2 = ComposableExpression(Node{Float64}(; feature=2); operators, variable_names)
    x3 = ComposableExpression(Node{Float64}(; feature=3); operators, variable_names)

    ex = 1.0 + x2 / x1

    @test ex([1.0], [2.0]) ≈ [3.0]

    @test ex([1.0, 1.0], [2.0, 2.0]) |> Base.Fix1(count, isnan) == 0
    @test ex([1.0, 0.0], [2.0, 2.0]) |> Base.Fix1(count, isnan) == 2

    x1_val = ValidVector([1.0, 2.0], false)
    x2_val = ValidVector([1.0, 2.0], false)
    @test ex(x1_val, x2_val).valid == false
end

@testitem "ValidVector helpful error messages" begin
    using SymbolicRegression
    using SymbolicRegression: ValidVector, ValidVectorMixError, ValidVectorAccessError

    vv = ValidVector([1.0, 2.0], true)
    v = [3.0, 4.0]

    # Helper function to get error message
    get_error_msg(err) =
        let io = IOBuffer()
            Base.showerror(io, err)
            String(take!(io))
        end

    # Test vector arithmetic errors encourage ValidVector wrapping
    err_mix = @test_throws ValidVectorMixError vv + v
    @test_throws ValidVectorMixError v * vv  # Test other direction too

    mix_msg = get_error_msg(err_mix.value)
    @test contains(
        mix_msg,
        "ValidVector handles validity checks, auto-vectorization, and batching in template expressions",
    )

    # Test array access errors mention .x and .valid
    err_access = @test_throws ValidVectorAccessError vv[1]
    @test_throws ValidVectorAccessError length(vv)
    @test_throws ValidVectorAccessError push!(vv, 5.0)

    access_msg = get_error_msg(err_access.value)
    @test contains(access_msg, "valid_ar.x[1]")
    @test contains(access_msg, "valid_ar.valid")
    @test contains(access_msg, "length(valid_ar.x)")
    @test contains(access_msg, "doesn't support direct array operations")
    @test contains(access_msg, "ValidVector handles validity/batching automatically")
end

@testitem "Test Number inputs" begin
    using SymbolicRegression: ComposableExpression, Node, ValidVector
    using DynamicExpressions: OperatorEnum

    operators = OperatorEnum(; binary_operators=(+, *))
    x1 = ComposableExpression(Node{Float64}(; feature=1); operators)
    x2 = ComposableExpression(Node{Float64}(; feature=2); operators)
    ex = x1 + x2

    @test ex(2.0, 3.0) ≈ 5.0
    @test isnan(ex(NaN, 3.0))
    @test ex(ValidVector([1.0], true), 2.0).x ≈ [3.0]
    @test ex(ValidVector([1.0, 1.0], true), 2.0).x ≈ [3.0, 3.0]
    @test ex(ValidVector([1.0, 1.0], false), 2.0).valid == false
end

@testitem "ValidVector operations with Union{} return type" begin
    using SymbolicRegression: ValidVector
    using SymbolicRegression.ComposableExpressionModule: apply_operator, _match_eltype

    error_op(::Any, ::Any) = error("This should cause Union{} inference")

    x = ValidVector([1.0, 2.0], false)
    y = ValidVector([3.0, 4.0], false)

    result = apply_operator(error_op, x, y)
    @test result isa ValidVector
    @test !result.valid
    @test result.x == [1.0, 2.0]

    a = ValidVector(Float32[1.0, 2.0], false)
    b = 1.0
    result2 = apply_operator(*, a, b)
    @test result2 isa ValidVector{<:AbstractArray{Float64}}

    # Test apply_operator when all inputs are valid
    valid_x = ValidVector([1.0, 2.0], true)
    valid_y = ValidVector([3.0, 4.0], true)
    valid_result = apply_operator(+, valid_x, valid_y)
    @test valid_result.valid == true
    @test valid_result.x ≈ [4.0, 6.0]

    # cover _match_eltype
    arr = [1.0, 2.0]
    @test _match_eltype(ValidVector{Vector{Float64}}, arr) === arr  # Same type
    arr_f32 = Float32[1.0, 2.0]
    @test _match_eltype(ValidVector{Vector{Float64}}, arr_f32) isa Vector{Float64}  # Different type
end

@testitem "Failed evaluations return the invalid value of the element type" begin
    using SymbolicRegression: ComposableExpression, Node
    using DynamicExpressions: DynamicExpressions as DE, OperatorEnum

    operators = OperatorEnum(; binary_operators=(/,), unary_operators=())
    zero_division(::Type{T}) where {T} = ComposableExpression(
        Node{T}(; op=1, l=Node{T}(; val=one(T)), r=Node{T}(; val=zero(T))); operators
    )
    @test isnan(zero_division(Float64)())
    @test isequal(zero_division(ComplexF64)(), DE.invalid_value(ComplexF64))

    struct Celsius
        value::Float64
    end
    Base.:/(a::Celsius, b::Celsius) = Celsius(a.value / b.value)
    DE.ValueInterfaceModule.is_valid(x::Celsius) = isfinite(x.value)
    DE.ValueInterfaceModule.invalid_value(::Type{Celsius}) = Celsius(NaN)

    x1 = Node{Celsius}(; feature=1)
    x2 = Node{Celsius}(; feature=2)
    ex = ComposableExpression(Node{Celsius}(; op=1, l=x1, r=x2); operators)
    out = ex([Celsius(1.0), Celsius(1.0)], [Celsius(2.0), Celsius(0.0)])
    @test out isa Vector{Celsius}
    @test all(x -> isnan(x.value), out)
end

@testitem "ComposableExpression copies accept break_sharing" begin
    using SymbolicRegression: ComposableExpression, GraphNode
    using DynamicExpressions: OperatorEnum, copy_node, get_child, get_contents

    operators = OperatorEnum(; binary_operators=(+,), unary_operators=())
    x = GraphNode{Float64}(; feature=1)
    ex = ComposableExpression(GraphNode{Float64}(; op=1, l=x, r=x); operators)
    shares(ex) = get_child(get_contents(ex), 1) === get_child(get_contents(ex), 2)
    @test shares(copy_node(ex))
    @test !shares(copy_node(ex; break_sharing=Val(true)))
end
