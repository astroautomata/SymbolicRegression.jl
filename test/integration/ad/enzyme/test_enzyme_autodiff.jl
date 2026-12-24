@testitem "Expression constant optimization with Enzyme" begin
    using SymbolicRegression
    using SymbolicRegression.ConstantOptimizationModule:
        Evaluator,
        EvaluatorContext,
        GradEvaluator,
        get_optimizable_parameters,
        optimize_constants
    using DynamicExpressions: get_scalar_constants
    using StableRNGs: StableRNG
    using Enzyme
    using DifferentiationInterface: AutoEnzyme

    backend = AutoEnzyme()
    default_args = (;
        binary_operators=(+, -, *),
        unary_operators=(sin,),
        autodiff_backend=backend,
        should_optimize_constants=true,
        optimizer_nrestarts=3,
        optimizer_probability=1.0,
        optimizer_iterations=1000,
    )

    @testset "Expression" begin
        options = Options(; default_args...)

        x1 = Expression(Node(Float64; feature=1); options.operators)
        x2 = Expression(Node(Float64; feature=2); options.operators)
        tree = 2.0 * x1 + sin(2.5 * x2 + 0.9) - 1.4

        rng = StableRNG(0)

        X = rand(rng, 2, 32) .* 10
        y = @. 2.1 * X[1, :] + sin(2.6 * X[2, :] + 0.8) - 1.5
        dataset = Dataset(X, y)

        member = PopMember(dataset, tree, options; deterministic=false)

        optimized_member, num_evals = optimize_constants(
            dataset, copy(member), options; rng=rng
        )

        @test optimized_member.loss < 1e-10
        @test num_evals > 0

        constants, _ = get_scalar_constants(optimized_member.tree)
        @test length(constants) == 4
        @test all(isfinite, constants)
    end

    @testset "TemplateExpression" begin
        spec = @template_spec(expressions = (f, g)) do x, y, z
            f(x, y) + 2.0 * g(3.0 * z)
        end
        options = Options(; default_args..., expression_spec=spec)

        arg1 = ComposableExpression(Node{Float64}(; feature=1); options.operators)

        true_f = 2.0 * arg1 - 1.5
        true_g = 0.9 * sin(arg1 * 0.2)

        init_f = 1.9 * arg1 - 1.4
        init_g = 0.8 * sin(arg1 * 0.25)

        true_tree = TemplateExpression(
            (; f=true_f, g=true_g); spec.structure, options.operators
        )
        init_tree = TemplateExpression(
            (; f=init_f, g=init_g); spec.structure, options.operators
        )

        rng = StableRNG(1)
        dataset = let
            X = rand(rng, 3, 32) .* 10
            y = true_tree(X)
            Dataset(X, y)
        end

        @test length(get_scalar_constants(true_tree)[1]) == 4

        member = PopMember(dataset, init_tree, options; deterministic=false)
        optimized_member, num_evals = optimize_constants(
            dataset, copy(member), options; rng=rng
        )

        @test optimized_member.loss < 1e-10
        @test num_evals > 0

        constants, _ = get_scalar_constants(optimized_member.tree)
        @test length(constants) == 4
        @test all(isfinite, constants)
    end

    @testset "TemplateExpression with parameters" begin
        spec = @template_spec(expressions = (f, g), parameters = (p=1,)) do x, y, z, w
            f(x, y) + g(3.0 * z) + p[1] * w
        end
        options = Options(; default_args..., expression_spec=spec)

        arg1 = ComposableExpression(Node{Float64}(; feature=1); options.operators)

        true_f = 2.0 * arg1 - 1.5
        true_g = 0.9 * sin(arg1 * 0.2)

        init_f = 1.9 * arg1 - 1.4
        init_g = 0.8 * sin(arg1 * 0.25)

        true_tree = TemplateExpression(
            (; f=true_f, g=true_g);
            spec.structure,
            options.operators,
            parameters=(; p=[0.9]),
        )
        init_tree = TemplateExpression(
            (; f=init_f, g=init_g);
            spec.structure,
            options.operators,
            parameters=(; p=[0.5]),
        )

        rng = StableRNG(0)
        dataset = let
            X = rand(rng, 4, 32) .* 10
            y = true_tree(X)
            Dataset(X, y)
        end

        @test length(get_scalar_constants(true_tree)[1]) == 5

        member = PopMember(dataset, init_tree, options; deterministic=false)
        optimized_member, num_evals = optimize_constants(
            dataset, copy(member), options; rng=rng
        )

        @test optimized_member.loss < 1e-10
        @test num_evals > 0

        @test get_metadata(optimized_member.tree).parameters.p ≈ [0.9]
    end

    @testset "Unsupported mode validation" begin
        options = Options(; default_args...)
        x1 = Expression(Node(Float64; feature=1); options.operators)
        tree = 2.0 * x1
        dataset = Dataset(reshape([1.0, 2.0], 1, :), [2.0, 4.0])
        _, refs = get_optimizable_parameters(tree, options)
        evaluator = Evaluator(tree, refs, EvaluatorContext(dataset, options, nothing))

        @test_throws ArgumentError GradEvaluator(
            evaluator, AutoEnzyme(; mode=Enzyme.Forward)
        )
    end
end

@testitem "Explicit Enzyme reverse mode returns the L2 loss and gradient" begin
    using SymbolicRegression
    using SymbolicRegression.ConstantOptimizationModule:
        Evaluator, EvaluatorContext, GradEvaluator, get_optimizable_parameters
    using DifferentiationInterface: AutoEnzyme
    using Enzyme: Enzyme

    backend = AutoEnzyme(; mode=Enzyme.Reverse)
    options = Options(; binary_operators=(*,), autodiff_backend=backend)
    dataset = Dataset(reshape([1.0, 2.0], 1, :), zeros(2))
    ex = 3.0 * Expression(Node(Float64; feature=1); options.operators)
    _, refs = get_optimizable_parameters(ex, options)
    evaluator = Evaluator(ex, refs, EvaluatorContext(dataset, options, nothing))
    g = GradEvaluator(evaluator, backend)
    G = zeros(1)
    @test g(nothing, G, [4.0]) == 40.0
    @test G == [20.0]
end

@testitem "Enzyme returns template gradients in optimizable parameter order" begin
    using SymbolicRegression
    using SymbolicRegression.ConstantOptimizationModule:
        Evaluator, EvaluatorContext, GradEvaluator, get_optimizable_parameters
    using DifferentiationInterface: AutoEnzyme
    using Enzyme: Enzyme

    struct OnlyConstant <: Function end
    (::OnlyConstant)(fs, params, (x,)) = fs.f(x) * params.p[1]
    struct ConstantRefs{R}
        inner::R
        fixed::Float64
    end
    function SymbolicRegression.get_optimizable_parameters(
        ::OnlyConstant, ex::TemplateExpression, options
    )
        values, refs = get_optimizable_parameters(nothing, ex, options)
        return values[1:1], ConstantRefs(refs, values[2])
    end
    function SymbolicRegression.set_optimizable_parameters!(
        ex::TemplateExpression, x, refs::ConstantRefs
    )
        return SymbolicRegression.set_optimizable_parameters!(
            ex, [only(x), refs.fixed], refs.inner
        )
    end
    function SymbolicRegression.extract_optimizable_gradient(
        grad::TemplateExpression, ex::TemplateExpression, refs::ConstantRefs
    )
        return SymbolicRegression.extract_optimizable_gradient(grad, ex, refs.inner)[1:1]
    end

    backend = AutoEnzyme()
    options = Options(; binary_operators=(*,), autodiff_backend=backend)
    dataset = Dataset(reshape([1.0, 2.0], 1, :), zeros(2))
    ctx = EvaluatorContext(dataset, options, nothing)
    combine(fs, params, (x,)) = fs.f(x) * params.p[1]
    for (combiner, x, loss, gradient) in (
        (combine, [4.0, 5.0], 400.0, [200.0, 160.0]), (OnlyConstant(), [4.0], 64.0, [32.0])
    )
        structure = TemplateStructure{(:f,),(:p,)}(combiner; num_parameters=(; p=1))
        f = ComposableExpression(Node{Float64}(; val=3.0); options.operators)
        ex = TemplateExpression((; f); structure, options.operators, parameters=(; p=[2.0]))
        initial, refs = get_optimizable_parameters(ex, options)
        g = GradEvaluator(Evaluator(ex, refs, ctx), backend)
        G = similar(initial)
        @test g(nothing, G, x) == loss
        @test G == gradient
    end
end
