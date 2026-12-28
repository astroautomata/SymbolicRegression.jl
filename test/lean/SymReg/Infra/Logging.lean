import SymReg.HofMig.Scores
import SymReg.Loss.Core
import Init.Data.Rat.Lemmas

namespace SymReg.Infra
open DynExpr
open SymReg.HofMig (Member Hof LossScale)

/-- SRLogger and constructor forwarding, src/Logging.jl:42-47.
Counter arithmetic uses mathematical Int, before Julia machine-Int overflow. -/
structure Logger where
  underlying : Nat
  interval : Int := 100
  step : Int := 0
  counter : Nat := 0
  deriving DecidableEq, Repr

-- Source: src/Logging.jl:49-51
def getLogger (logger : Logger) : Nat := logger.underlying

-- Source: src/Logging.jl:52-54
def shouldLog (logger : Logger) : Bool :=
  decide (logger.interval > 0) && decide (logger.step % logger.interval = 0)

-- Source: src/Logging.jl:55-58
def incrementLogStep (logger : Logger) : Logger := { logger with step := logger.step + 1 }

inductive LogEffect where
  | payload
  | scope (logger : Nat)
  | info (logger : Nat) (message : String) (data : Nat)
  | writeStep (counter : Nat) (value : Int)
  deriving DecidableEq

-- Source: src/Logging.jl:60-62
-- function LG.with_logger(f::Function, logger::AbstractSRLogger)
--     return LG.with_logger(f, get_logger(logger))
-- end
def withLogger {α : Type} (logger : Logger) (setup : Nat → Jl Unit)
    (f : Unit → ReaderT Nat Jl α) : Jl α := do
  let id := getLogger logger
  setup id
  (f ()).run id

-- Source: src/Logging.jl:82-90
-- is_terminal = all(iszero, state.cycles_remaining)
-- if should_log(logger) || (logger.log_interval > 0 && is_terminal)
--     data = log_payload(logger, state, datasets, options)
--     LG.with_logger(logger) do
--         @info("search", data = data)
--     end
-- end
-- increment_log_step!(logger)
-- return nothing
def loggingCallback (logger : Logger) (cycles : List Int)
    (payload : Jl Nat) (setup : Nat → Jl Unit) (info : Nat → String → Nat → Jl Unit) :
    Jl Unit × Logger × List LogEffect :=
  let terminal := cycles.all (· == 0)
  let complete := fun effects =>
    let updated := incrementLogStep logger
    (.ok (), updated, effects ++ [.writeStep updated.counter updated.step])
  if shouldLog logger || (decide (logger.interval > 0) && terminal) then
    match payload with
    | .error e => (.error e, logger, [.payload])
    | .ok data =>
      let id := getLogger logger
      let prior : List LogEffect := [.payload, .scope id]
      let callback (_ : Unit) : ReaderT Nat Jl (Jl Unit × List LogEffect) :=
        fun active => .ok (info active "search" data, [.info active "search" data])
      match withLogger logger setup callback with
      | .error e => (.error e, logger, prior)
      | .ok (result, observed) =>
        match result with
        | .error e => (.error e, logger, prior ++ observed)
        | .ok () => complete (prior ++ observed)
  else complete []

private def scopeEffects (effects : List LogEffect) : List LogEffect :=
  effects.filter (fun e => match e with | .scope .. | .info .. => true | _ => false)

def loggerInterval : Prop := ∀ logger cycles data setup info,
  cycles.all (· == 0) = false →
  scopeEffects (loggingCallback logger cycles (.ok data) setup info).2.2 =
    if 0 < logger.interval ∧ logger.interval ∣ logger.step then
      match setup logger.underlying with
      | .error _ => [.scope logger.underlying]
      | .ok () => [.scope logger.underlying,.info logger.underlying "search" data]
    else []

theorem loggerInterval_holds : loggerInterval := by
  intro logger cycles data setup info h
  by_cases hp : 0 < logger.interval <;>
    by_cases hm : logger.step % logger.interval = 0 <;>
    cases hs : setup logger.underlying <;>
    cases hi : info logger.underlying "search" data <;>
    simp [loggingCallback, withLogger, scopeEffects, shouldLog, getLogger, h, hp, hm, hs, hi,
      Int.dvd_iff_emod_eq_zero, Bind.bind, Except.bind, ReaderT.run]

def loggerPeriodicity : Prop := ∀ logger,
  0 < logger.interval →
  shouldLog { logger with step := 0 } = true ∧
  (∀ step, 0 < step → step < logger.interval →
    shouldLog { logger with step } = false) ∧
  shouldLog { logger with step := logger.step + logger.interval } = shouldLog logger

theorem loggerPeriodicity_holds : loggerPeriodicity := by
  intro logger h
  refine ⟨by simp [shouldLog,h], ?_, by simp [shouldLog]⟩
  intro step hpos hlt
  have hm : step % logger.interval = step := Int.emod_eq_of_lt (by omega) hlt
  simp [shouldLog,h,hm,show step ≠ 0 by omega]

def loggerFirstTerminal : Prop := ∀ logger cycles data setup info,
  0 < logger.interval → (logger.step = 0 ∨ cycles.all (· == 0) = true) →
  scopeEffects (loggingCallback logger cycles (.ok data) setup info).2.2 =
    match setup logger.underlying with
    | .error _ => [.scope logger.underlying]
    | .ok () => [.scope logger.underlying,.info logger.underlying "search" data]

theorem loggerFirstTerminal_holds : loggerFirstTerminal := by
  intro logger cycles data setup info hp h
  rcases h with hz | ht <;>
    cases hs : setup logger.underlying <;>
    cases he : info logger.underlying "search" data <;>
    simp [loggingCallback, withLogger, scopeEffects, shouldLog, getLogger, *, Bind.bind,
      Except.bind, ReaderT.run]

def loggerDisabled : Prop := ∀ logger cycles payload setup info,
  logger.interval ≤ 0 →
  loggingCallback logger cycles payload setup info =
    (.ok (), { logger with step := logger.step + 1 },
      [.writeStep logger.counter (logger.step + 1)])

theorem loggerDisabled_holds : loggerDisabled := by
  intro logger cycles payload setup info h
  have hn : ¬ 0 < logger.interval := by omega
  simp [loggingCallback,shouldLog,hn,incrementLogStep]

def loggerForwarding : Prop := ∀ logger setup (f : Unit → ReaderT Nat Jl Nat),
  getLogger logger = logger.underlying ∧
  (∀ e, setup logger.underlying = .error e → withLogger logger setup f = .error e) ∧
  (setup logger.underlying = .ok () → withLogger logger setup f = (f ()).run logger.underlying) ∧
  (incrementLogStep logger).step = logger.step + 1 ∧
  (incrementLogStep logger).counter = logger.counter ∧
  (incrementLogStep logger).underlying = logger.underlying

theorem loggerForwarding_holds : loggerForwarding := by
  intro logger setup f
  refine ⟨rfl,?_,?_,rfl,rfl,rfl⟩
  · intro e h
    simp [withLogger,getLogger,h,Bind.bind,Except.bind]
  · intro h
    simp [withLogger,getLogger,h,Bind.bind,Except.bind]

example : (0 : Int) < 1 ∧ (0 : Int) ≤ 0 ∧ ([1] : List Int).all (· == 0) = false := by decide

/-- Numeric services for pareto_volume, src/Logging.jl:174-201. `epsilon` is eps(L).
Models loss types that promote to Float64; wider types keep their own precision. -/
structure HeightServices where
  epsilon : JF
  log1p : JF → Jl JF
  log : JF → Jl JF
  asinh : JF → Jl JF
  exp : JF → Jl JF

private def round64 := SymReg.Loss.LossPrecision.round .float64

-- Source: src/Logging.jl:181-192
def stepHeight (s : HeightServices) (baseline : JF) : LossScale → Jl (JF → Jl JF)
  | .log => pure fun loss => do
    let reference := if SymReg.HofMig.less (.fin 0) baseline then round64 baseline else .fin 1
    let ratio := round64 (round64 loss / reference)
    let numerator ← s.log1p (round64 (.fin 1 / round64 (ratio + s.epsilon)))
    pure (round64 (numerator / (← s.log (.fin 10))))
  | .linear => pure fun loss => do
    let gain := round64 (round64 baseline - round64 loss)
    pure (round64 ((← s.exp (← s.asinh gain)) / .fin 2))
  | .other => throw (.argumentError "`loss_scale` must be `:log` or `:linear`")

-- Source: src/Logging.jl:194-199
private def sumSteps (height : JF → Jl JF) (stop : Int) : List (Int × JF) → JF → Jl JF
  | [], volume => pure volume
  | (c, loss) :: rest, volume => do
    let next := (rest.head?.map Prod.fst).getD stop
    let area := round64 ((← height loss) * round64 (.fin ((next - c : Int) : Rat)))
    sumSteps height stop rest (round64 (volume + area))

-- Source: src/Logging.jl:174-201
def paretoVolume (losses : List JF) (complexities : List Int) (maxsize : Int)
    (baseline : JF) (scale : LossScale) (s : HeightServices) : Jl JF := do
  let height ← stepHeight s baseline scale
  if losses.length != complexities.length then
    throw (.dimensionMismatch "eachindex: arrays have different indices")
  sumSteps height (maxsize + 1) (complexities.zip losses) (.fin 0)

/-- Typed contents of _log_scalars, src/Logging.jl:117-166. Tree rendering and
complexity are supplied services; the front itself reuses HofMig. -/
structure ScalarPayload where
  populationComplexities : List Int
  minLoss : JF
  paretoVolume : JF
  equations : Int → Option (JF × String)

/-- Dict construction in src/Logging.jl:159-163: later repeated complexity keys
overwrite earlier equation values. -/
def equationDictionary (writes : List (Int × JF × String)) : Int → Option (JF × String) :=
  writes.foldl (fun d (key,loss,equation) =>
    fun k => if k = key then some (loss,equation) else d k) (fun _ => none)

-- Source: src/Logging.jl:125-165
-- out["population"] = Dict(["complexities" => let
--     complexities = Int[]
--     for pop in pops, member in pop.members
--         push!(complexities, compute_complexity(member, options))
--     end
--     complexities
-- end])
-- dominating = calculate_pareto_frontier(hall_of_fame)
-- trees = [member.tree for member in dominating]
-- losses = L[member.loss for member in dominating]
-- complexities = Int[compute_complexity(member, options) for member in dominating]
-- out["summaries"] = Dict([
--     "min_loss" => length(dominating) > 0 ? dominating[end].loss : L(Inf),
--     "pareto_volume" => pareto_volume(
--         losses, complexities, options.maxsize, dataset.baseline_loss,
--         options.loss_scale,
--     ),
-- ])
-- out["equations"] = let
--     equations = String[
--         string_tree(member.tree, options; variable_names=dataset.variable_names) for
--         member in dominating
--     ]
--     Dict([
--         "complexity=" * string(complexities[i_eqn]) =>
--             Dict("loss" => losses[i_eqn], "equation" => equations[i_eqn]) for
--         i_eqn in eachindex(complexities, losses, equations)
--     ])
-- end
def logScalars {S : Type} (pops : List (List Member)) (hall : Hof) (fresh : Nat)
    (complexity : Member → ExceptT JlError (StateM S) Int)
    (render : Member → Jl String) (convertLoss : JF → Jl JF)
    (maxsize : Int) (baseline : JF) (scale : LossScale) (s : HeightServices) :
    ExceptT JlError (StateM S) ScalarPayload := do
  let popSizes ← pops.flatten.mapM complexity
  let front := (SymReg.HofMig.calculatePareto hall fresh).1
  let losses := front.map Member.loss
  let sizes ← front.mapM complexity
  let minLoss ← ExceptT.mk fun s =>
    (match front.getLast? with | none => convertLoss .posInf | some m => .ok m.loss, s)
  let area ← ExceptT.mk fun state => (paretoVolume losses sizes maxsize baseline scale s, state)
  let equations ← ExceptT.mk fun s => (front.mapM render, s)
  pure ⟨popSizes, minLoss, area,
    equationDictionary (sizes.zip (losses.zip equations))⟩

/-- log_payload's single-output flattening versus output<i> nesting,
src/Logging.jl:93-115. Empty datasets yield no per-output keys. num_evals is always
an outer key and is the sum of the full evaluation array. -/
structure LogPayload where
  single : Option ScalarPayload
  outputs : List (String × ScalarPayload)
  numEvals : JF

-- Source: src/Logging.jl:99-114; src/SearchUtils.jl:895
-- d = Ref(Dict{String,Any}())
-- for i in eachindex(datasets, state.halls_of_fame)
--     out = _log_scalars(;
--         pops=state.last_pops[i], hall_of_fame=state.halls_of_fame[i],
--         dataset=datasets[i], options,
--     )
--     if length(datasets) == 1
--         d[] = out
--     else
--         d[]["output$(i)"] = out
--     end
-- end
-- d[]["num_evals"] = sum(sum, state.num_evals)
-- return d[]
def logPayload (outputs : List ScalarPayload) (evaluations : List (List JF)) : LogPayload :=
  let sum64 := SymReg.Loss.pairwiseSum .float64
  ⟨if outputs.length = 1 then outputs.head? else none,
    if outputs.length = 1 then [] else (outputs.zipIdx 1).map
      (fun (v,i) => ("output" ++ toString i,v)),
    sum64 (evaluations.map sum64)⟩

def loggerPayloadShape : Prop := ∀ outputs evaluations,
  let result := logPayload outputs evaluations
  (∀ out, outputs = [out] → result.single = some out ∧ result.outputs = []) ∧
  (outputs.length ≠ 1 → result.single = none ∧
    result.outputs.length = outputs.length ∧
    ∀ i out, outputs[i]? = some out →
      result.outputs[i]? = some ("output" ++ toString (i + 1),out)) ∧
  result.numEvals = SymReg.Loss.pairwiseSum .float64
    (evaluations.map (SymReg.Loss.pairwiseSum .float64))

private def observedComplexity (size : Member → Int) (m : Member) :
    ExceptT JlError (StateM (List (Nat × Int))) Int :=
  ExceptT.mk fun writes => (.ok (size m), writes ++ [(m.objectId, size m)])

def loggerScalarContents : Prop := ∀ pops hall fresh (size : Member → Int)
    (render : Member → String) convertLoss maxsize baseline scale s,
  let front := (SymReg.HofMig.calculatePareto hall fresh).1
  let observed := ((logScalars pops hall fresh (observedComplexity size)
    (fun m => .ok (render m)) convertLoss maxsize baseline scale s).run [])
  observed.2 = (pops.flatten ++ front).map (fun m => (m.objectId,size m)) ∧
  (front = [] → ∀ e, convertLoss .posInf = .error e → observed.1 = .error e) ∧
  ∀ out, observed.1 = .ok out →
    out.populationComplexities = pops.flatten.map size ∧
    (∀ key, out.equations key =
      ((front.filter (fun m => size m == key)).getLast?).map
        (fun (m : Member) => (m.loss, render m)))

def volumeBoundary : Prop := ∀ maxsize baseline s,
  (∀ losses sizes, paretoVolume losses sizes maxsize baseline .other s =
    .error (.argumentError "`loss_scale` must be `:log` or `:linear`")) ∧
  ∀ scale, scale ≠ .other →
    paretoVolume [] [] maxsize baseline scale s = .ok (.fin 0) ∧
    ∀ losses sizes, losses.length ≠ sizes.length →
      paretoVolume losses sizes maxsize baseline scale s =
        .error (.dimensionMismatch "eachindex: arrays have different indices")

theorem volumeBoundary_holds : volumeBoundary := by
  intro maxsize baseline s
  refine ⟨fun _ _ => rfl, ?_⟩
  intro scale valid
  cases scale with
  | other => contradiction
  | log | linear =>
    refine ⟨rfl, ?_⟩
    intro losses sizes h
    simp [paretoVolume, stepHeight, h]
    rfl

end SymReg.Infra
