@testitem "Closed-form derivatives of safe_log and safe_pow on real inputs" begin
    using SymbolicRegression
    using SymbolicRegression: safe_log, safe_pow
    using SymbolicRegression.CoreModule.OperatorsModule:
        DD, ForwardDiff, SafeLogDerivative, SafePowDerivative, SpecialFunctions

    function log_deriv_op(n::Int)
        op = safe_log
        for _ in 1:n
            op = DD.operator_derivative(op, Val(1), Val(1))
        end
        return op
    end

    function pow_deriv_op(a::Int, b::Int)
        op = safe_pow
        for _ in 1:a
            op = DD.operator_derivative(op, Val(2), Val(1))
        end
        for _ in 1:b
            op = DD.operator_derivative(op, Val(2), Val(2))
        end
        return op
    end

    function fd_nth(f, n::Int, x)
        n == 0 && return f(x)
        return ForwardDiff.derivative(u -> fd_nth(f, n - 1, u), x)
    end

    fd_pow(a::Int, b::Int, x, y) = fd_nth(u -> fd_nth(v -> u^v, b, y), a, x)

    for T in (Float16, Float32, Float64)
        rtol = T === Float16 ? 2e-2 : (T === Float32 ? 1e-5 : 1e-11)

        for n in 1:5
            op = log_deriv_op(n)
            @test op === SafeLogDerivative{n}()
            for x in (T(0.5), T(1.75), T(3.25))
                got = op(x)
                ref = fd_nth(log, n, Float64(x))
                @test got isa T
                @test isapprox(Float64(got), ref; rtol)
            end
        end

        for a in 0:4, b in 0:(4 - a)
            (a == 0 && b == 0) && continue
            op = pow_deriv_op(a, b)
            @test op === SafePowDerivative{a,b}()
            for (x, y) in ((T(1.75), T(2.25)), (T(0.75), T(-1.5)), (T(2.0), T(3.0)))
                got = op(x, y)
                ref = fd_pow(a, b, Float64(x), Float64(y))
                @test got isa T
                @test isapprox(Float64(got), ref; rtol, atol=T === Float16 ? 1e-2 : 0.0)
            end
        end

        for a in 1:4
            op = pow_deriv_op(a, 0)
            for (x, y) in ((T(-2.0), T(3.0)), (T(-2.0), T(2.0)), (T(-2.0), T(-2.0)))
                got = op(x, y)
                ff = prod(k -> Float64(y) - k, 0:(a - 1))
                ref = iszero(ff) ? 0.0 : ff * Float64(x)^(Float64(y) - a)
                @test got isa T
                @test isapprox(Float64(got), ref; rtol, atol=T === Float16 ? 1e-2 : 1e-12)
            end
        end
    end

    op25 = log_deriv_op(25)
    @test op25 === SafeLogDerivative{25}()
    @test isapprox(op25(2.0), SpecialFunctions.gamma(25.0) / 2.0^25; rtol=1e-12)
end

@testitem "Domain handling and edge cases for safe_log and safe_pow derivatives" begin
    using SymbolicRegression
    using SymbolicRegression: D, safe_log, safe_pow
    using SymbolicRegression.CoreModule.OperatorsModule:
        ForwardDiff, SafeLogDerivative, SafePowDerivative
    using DynamicExpressions: Expression, Node, OperatorEnum

    for T in (Float32, Float64)
        for n in 1:5
            op = SafeLogDerivative{n}()
            for x in (T(0.0), T(-1.0), T(NaN))
                got = op(x)
                @test got isa T
                @test isnan(got)
            end
        end
    end

    for (a, b) in ((0, 1), (0, 2), (1, 1), (2, 1), (1, 2))
        op = SafePowDerivative{a,b}()
        for (x, y) in ((-2.0, 2.0), (-2.0, 3.0), (-2.0, -1.0), (-2.0, 2.5))
            @test isnan(op(x, y))
        end
    end

    operators = OperatorEnum(1 => (safe_log,), 2 => (+, -, *, /, safe_pow))
    variable_names = ["x1", "x2"]
    x1 = Expression(Node{Float64}(; feature=1); operators, variable_names)
    x2 = Expression(Node{Float64}(; feature=2); operators, variable_names)

    ex_xy = (x1 - 2.0)^x2
    X_neg_int = [0.0; 2.0;;]
    @test isnan(only(D(ex_xy, 2)(X_neg_int)))
    @test isnan(only(D(D(ex_xy, 2), 2)(X_neg_int)))
    @test isnan(only(D(D(ex_xy, 1), 2)(X_neg_int)))

    ex_sq = (x1 - 2.0)^2.0
    @test only(D(ex_sq, 1)(X_neg_int)) == -4.0
    @test only(D(D(ex_sq, 1), 1)(X_neg_int)) == 2.0

    @test SafePowDerivative{1,0}()(0.0, 2.0) == 0.0
    @test SafePowDerivative{2,0}()(0.0, 2.0) == 2.0
    @test SafePowDerivative{3,0}()(0.0, 2.0) == 0.0
    @test SafePowDerivative{4,0}()(0.0, 2.0) == 0.0

    @test SafePowDerivative{0,1}()(0.0, 2.5) == 0.0
    @test SafePowDerivative{2,1}()(0.0, 2.5) == 0.0
    @test isnan(SafePowDerivative{2,1}()(0.0, 2.0))
    @test isnan(SafePowDerivative{0,1}()(0.0, 0.0))
    @test isnan(SafePowDerivative{1,0}()(0.0, 0.5))

    @test isnan(SafePowDerivative{3,0}()(NaN, 2.0))
    @test isnan(SafePowDerivative{1,0}()(2.0, NaN))
    @test isnan(SafePowDerivative{0,1}()(2.0, NaN))
    @test isnan(SafePowDerivative{0,1}()(1.0, NaN))

    @test ForwardDiff.derivative(c -> SafePowDerivative{1,0}()(3.0, c), 2.0) ≈
        3.0 + 6.0 * log(3.0)
    @testset "Dual tangent survives zero falling-factorial short-circuit" begin
        @test ForwardDiff.derivative(c -> SafePowDerivative{3,0}()(3.0, c), 2.0) ≈ 2.0 / 3.0
    end
    @test ForwardDiff.derivative(x -> SafePowDerivative{1,1}()(x, 2.5), 3.0) ≈
        SafePowDerivative{2,1}()(3.0, 2.5)
    @test ForwardDiff.derivative(y -> SafePowDerivative{1,1}()(3.0, y), 2.5) ≈
        SafePowDerivative{1,2}()(3.0, 2.5)
    @test ForwardDiff.derivative(x -> SafeLogDerivative{1}()(x), 2.5) ≈
        SafeLogDerivative{2}()(2.5)
end

@testitem "Closed-form derivatives of safe_log and safe_pow on complex inputs" begin
    using SymbolicRegression.CoreModule.OperatorsModule:
        ForwardDiff, SafeLogDerivative, SafePowDerivative

    function holomorphic_nth(f, n::Int, z::Complex)
        n == 0 && return f(z)
        return ForwardDiff.derivative(
            a -> holomorphic_nth(f, n - 1, complex(a, imag(z))), real(z)
        )
    end

    function holomorphic_pow(a::Int, b::Int, z::Complex, w::Complex)
        return holomorphic_nth(u -> holomorphic_nth(v -> u^v, b, w), a, z)
    end

    for CT in (ComplexF32, ComplexF64)
        rtol = CT === ComplexF32 ? 1e-5 : 1e-11

        for n in 1:5
            op = SafeLogDerivative{n}()
            for z in (CT(1.5 - 0.75im), CT(-1.2 + 0.8im))
                got = op(z)
                ref = holomorphic_nth(log, n, ComplexF64(z))
                @test got isa CT
                @test isapprox(ComplexF64(got), ref; rtol)
            end
        end

        for a in 0:4, b in 0:(4 - a)
            (a == 0 && b == 0) && continue
            op = SafePowDerivative{a,b}()
            for (z, w) in
                ((CT(1.3 + 0.6im), CT(2.1 - 0.4im)), (CT(-1.1 + 0.5im), CT(1.7 + 0.3im)))
                got = op(z, w)
                ref = holomorphic_pow(a, b, ComplexF64(z), ComplexF64(w))
                @test got isa CT
                @test isapprox(ComplexF64(got), ref; rtol)
            end
        end
    end

    @test SafePowDerivative{3,0}()(0.0 + 0.0im, 2.0 + 0.0im) === (0.0 + 0.0im)
    @test isnan(SafePowDerivative{1,0}()(ComplexF64(NaN, 0.0), ComplexF64(2.0, 0.0)))
    @test isnan(SafePowDerivative{3,0}()(ComplexF64(NaN, 0.0), ComplexF64(2.0, 0.0)))
    @test isnan(SafePowDerivative{1,0}()(ComplexF64(2.0, 0.0), ComplexF64(NaN, 0.0)))
end

@testitem "End-to-end DynamicDiff expressions, printing, inference, and allocations" begin
    using SymbolicRegression
    using SymbolicRegression: D, safe_log, safe_pow
    using SymbolicRegression.CoreModule.OperatorsModule:
        DD, ForwardDiff, SafeLogDerivative, SafePowDerivative
    using DynamicExpressions: Expression, Node, OperatorEnum, get_operators, string_tree
    using Test

    operators = OperatorEnum(1 => (safe_log,), 2 => (+, -, *, /, safe_pow))
    variable_names = ["x1", "x2"]
    x1 = Expression(Node{Float64}(; feature=1); operators, variable_names)
    x2 = Expression(Node{Float64}(; feature=2); operators, variable_names)

    ex = log(x1) * x2 + 0.3^x2 - x1^1.7
    dx1 = D(ex, 1)
    dx2 = D(ex, 2)
    dxx = D(dx1, 1)
    dxy = D(dx1, 2)
    dyx = D(dx2, 1)
    dyy = D(dx2, 2)

    for dex in (dx1, dx2, dxx, dxy, dyx, dyy)
        ops = get_operators(dex)
        for op_tuple in ops.ops
            for op in op_tuple
                @test !(op isa DD.OperatorDerivative)
            end
        end
    end

    f_ref(v) = log(v[1]) * v[2] + 0.3^v[2] - v[1]^1.7
    X = [0.5 1.2 2.7 4.1; -1.3 0.4 1.8 2.5]
    for j in axes(X, 2)
        v = X[:, j]
        g = ForwardDiff.gradient(f_ref, v)
        h = ForwardDiff.hessian(f_ref, v)
        @test dx1(X)[j] ≈ g[1]
        @test dx2(X)[j] ≈ g[2]
        @test dxx(X)[j] ≈ h[1, 1]
        @test dxy(X)[j] ≈ h[1, 2]
        @test dyx(X)[j] ≈ h[2, 1]
        @test dyy(X)[j] ≈ h[2, 2]
    end

    op12 = DD.operator_derivative(
        DD.operator_derivative(safe_pow, Val(2), Val(1)), Val(2), Val(2)
    )
    op21 = DD.operator_derivative(
        DD.operator_derivative(safe_pow, Val(2), Val(2)), Val(2), Val(1)
    )
    @test op12 === op21 === SafePowDerivative{1,1}()

    ex_pow = x1^x2
    ex_pow_12 = D(D(ex_pow, 1), 2)
    ex_pow_21 = D(D(ex_pow, 2), 1)
    @test SafePowDerivative{1,1}() in get_operators(ex_pow_12).ops[2]
    @test SafePowDerivative{1,1}() in get_operators(ex_pow_21).ops[2]
    @test ex_pow_12(X) ≈ ex_pow_21(X)

    @test occursin("∂log", string_tree(dx1))
    @test occursin("∂₁[^]", string_tree(dx1))
    @test occursin("∂₂[^]", string_tree(dx2))
    @test occursin("∂∂log", string_tree(dxx))
    @test occursin("∂₁∂₂[^]", string_tree(ex_pow_12))

    dual = ForwardDiff.Dual(2.5, 1.0)
    for op in (SafeLogDerivative{1}(), SafeLogDerivative{2}(), SafeLogDerivative{3}())
        @inferred op(2.5)
        @inferred op(2.5f0)
        @inferred op(Float16(2.5))
        @inferred op(2.5 + 1.0im)
        @inferred op(2.5f0 + 1.0f0im)
        @inferred op(dual)
    end
    for op in (
        SafePowDerivative{1,0}(),
        SafePowDerivative{0,1}(),
        SafePowDerivative{1,1}(),
        SafePowDerivative{2,1}(),
        SafePowDerivative{2,2}(),
        SafePowDerivative{3,3}(),
    )
        @inferred op(2.5, 3.0)
        @inferred op(2.5f0, 3.0f0)
        @inferred op(Float16(2.5), Float16(3.0))
        @inferred op(2.5 + 1.0im, 3.0 - 0.5im)
        @inferred op(2.5f0 + 1.0f0im, 3.0f0 - 0.5f0im)
        @inferred op(dual, 3.0)
        @inferred op(2.5, dual)
    end

    alloc_unary(op, x) = @allocated op(x)
    alloc_binary(op, x, y) = @allocated op(x, y)
    for op in (SafeLogDerivative{1}(), SafeLogDerivative{2}(), SafeLogDerivative{3}())
        op(2.5)
        @test alloc_unary(op, 2.5) == 0
    end
    for op in (
        SafePowDerivative{1,0}(),
        SafePowDerivative{0,1}(),
        SafePowDerivative{1,1}(),
        SafePowDerivative{2,1}(),
        SafePowDerivative{2,2}(),
        SafePowDerivative{3,3}(),
    )
        op(2.5, 3.0)
        @test alloc_binary(op, 2.5, 3.0) == 0
    end

    @test isempty(Test.detect_ambiguities(SymbolicRegression.CoreModule.OperatorsModule))
end

@testitem "DynamicQuantities and generic fallbacks for safe_log and safe_pow derivatives" begin
    using SymbolicRegression
    using SymbolicRegression.CoreModule.OperatorsModule:
        SafeLogDerivative, SafePowDerivative
    using SymbolicRegression.DimensionalAnalysisModule:
        DimensionError, Quantity, dimension, ustrip

    qx = Quantity(2.0; length=1)
    qdimless = Quantity(2.0)
    qy = Quantity(3.0)

    dlog1 = @inferred SafeLogDerivative{1}()(qx)
    @test ustrip(dlog1) ≈ 0.5
    @test dimension(dlog1) == dimension(inv(qx))
    dlog2 = @inferred SafeLogDerivative{2}()(qx)
    @test ustrip(dlog2) ≈ -0.25
    @test dimension(dlog2) == dimension(inv(qx^2))
    @test ustrip(@inferred SafeLogDerivative{1}()(qdimless)) ≈ 0.5
    @test dimension(SafeLogDerivative{1}()(qdimless)) == dimension(qdimless)

    dpow10 = @inferred SafePowDerivative{1,0}()(qx, qy)
    @test ustrip(dpow10) ≈ 12.0
    @test dimension(dpow10) == dimension(qx^2)
    dpow20 = @inferred SafePowDerivative{2,0}()(qx, qy)
    @test ustrip(dpow20) ≈ 12.0
    @test dimension(dpow20) == dimension(qx)
    dpow40 = @inferred SafePowDerivative{4,0}()(qx, qy)
    @test iszero(ustrip(dpow40))
    @test ustrip(@inferred SafePowDerivative{1,0}()(qx, 3.0)) ≈ 12.0
    @test dimension(SafePowDerivative{1,0}()(qx, 3.0)) == dimension(qx^2)

    @test ustrip(@inferred SafePowDerivative{0,1}()(qdimless, qy)) ≈ 8.0 * log(2.0)
    @test ustrip(@inferred SafePowDerivative{1,1}()(qdimless, qy)) ≈
        4.0 * (1.0 + 3.0 * log(2.0))
    @test iszero(ustrip(@inferred SafePowDerivative{2,1}()(Quantity(0.0), qy)))
    @test isnan(ustrip(@inferred SafePowDerivative{2,1}()(Quantity(0.0), Quantity(2.0))))
    @test isnan(ustrip(@inferred SafePowDerivative{1,0}()(Quantity(NaN; length=1), qy)))
    @test_throws DimensionError SafePowDerivative{0,1}()(qx, qy)
    @test_throws DimensionError SafePowDerivative{1,0}()(qx, Quantity(3.0; length=1))

    @test (@inferred SafeLogDerivative{1}()(2)) == 0.5
    @test (@inferred SafeLogDerivative{2}()(2)) == -0.25
    @test (@inferred SafeLogDerivative{3}()(2)) == 0.25
    @test (@inferred SafePowDerivative{1,0}()(2, 3)) == 12
    @test (@inferred SafePowDerivative{2,0}()(2, 3)) == 12
    @test (@inferred SafePowDerivative{0,1}()(2, 3)) ≈ 8.0 * log(2.0)
    @test (@inferred SafePowDerivative{1,1}()(2, 3)) ≈ 4.0 * (1.0 + 3.0 * log(2.0))
    @test (@inferred SafePowDerivative{2,1}()(2, 3)) ≈ 2.0 * (5.0 + 6.0 * log(2.0))
end
