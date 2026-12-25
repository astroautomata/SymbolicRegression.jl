@testitem "Test logging" begin
    using SymbolicRegression
    using TensorBoardLogger: TensorBoardLogger, TBLogger
    using Logging: Logging, SimpleLogger
    using LoggingExtras: TeeLogger
    using MLJBase: machine, fit!

    include(joinpath(@__DIR__, "..", "..", "..", "..", "test_params.jl"))

    dir = mktempdir()
    buf = IOBuffer()
    simple_logger = SimpleLogger(buf)
    tb_logger = TBLogger(dir, TensorBoardLogger.tb_overwrite)

    logger = SRLogger(; logger=TeeLogger(simple_logger, tb_logger), log_interval=2)

    niterations = 4
    populations = 36
    model = SRRegressor(;
        binary_operators=[+, -, *, mod],
        unary_operators=[],
        maxsize=40,
        niterations,
        populations,
        logger,
        parallelism=:multiprocessing,
        # Test we can load extra packages:
        worker_imports=[:LoggingExtras],
    )

    X = (a=rand(500), b=rand(500))
    y = @. 2 * cos(X.a * 23.5) - X.b^2
    mach = machine(model, X, y)

    fit!(mach)

    # Check TensorBoardLogger
    b = TensorBoardLogger.steps(tb_logger)
    # Interval-selected records, the forced terminal record, and TensorBoard metadata:
    @test length(b) == (niterations * populations ÷ 2) + 2
    files_and_dirs = readdir(dir)
    @test length(files_and_dirs) == 1
    @test occursin(r"events\.out\.tfevents", only(files_and_dirs))

    # Check SimpleLogger
    s = String(take!(buf))
    @test occursin(r"search\s*\n\s*│\s*data\s*=\s*", s)
end
