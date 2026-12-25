import SymReg.HofMig.Core
import SymReg.Loss.Core
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat

namespace SymReg.Infra
open DynExpr
open SymReg.HofMig (Member Hof)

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

/-- Numeric services for src/Logging.jl:203-219. `epsilon` is eps(L). Heights are
modeled for loss types that promote to Float64; wider types keep their own precision. -/
structure HeightServices where
  epsilon : JF
  log1p : JF → Jl JF
  log : JF → Jl JF
  hypot : JF → JF → Jl JF

private def round64 := SymReg.Loss.LossPrecision.round .float64

-- Source: src/Logging.jl:203-206
def logHeight (s : HeightServices) (loss baseline : JF) : Jl JF := do
  let reference := if SymReg.HofMig.less (.fin 0) baseline then round64 baseline else .fin 1
  let ratio := round64 (loss / reference)
  let numerator ← s.log1p (round64 (.fin 1 / round64 (ratio + s.epsilon)))
  pure (round64 (numerator / (← s.log (.fin 10))))

-- Source: src/Logging.jl:212-217
def linearHeight (s : HeightServices) (loss baseline : JF) : Jl JF := do
  let gain := round64 (round64 baseline - round64 loss)
  let h ← s.hypot gain (.fin 1)
  if SymReg.HofMig.less (.fin 0) gain then
    pure (round64 (round64 (gain + h) / .fin 2))
  else
    pure (round64 (.fin 1 / round64 (.fin 2 * round64 (h - gain))))

/-- The next step starts at the following complexity, or maxsize + 1 for the last
step. Both the Float64 model and the exact sum use this loop (src/Logging.jl:186-196). -/
private def foldSteps {ι α β : Type} {m : Type → Type} [Monad m] (stop : ι)
    (add : β → α → ι → ι → m β) : List (ι × α) → β → m β
  | [], volume => pure volume
  | (c, loss) :: rest, volume => do
    let next := (rest.head?.map Prod.fst).getD stop
    foldSteps stop add rest (← add volume loss c next)

-- Source: src/Logging.jl:179-197
def paretoVolume (losses : List JF) (complexities : List Int) (maxsize : Int)
    (baseline : JF) (linear : Bool) (s : HeightServices) : Jl JF := do
  if losses.length != complexities.length then
    throw (.dimensionMismatch "eachindex: arrays have different indices")
  foldSteps (maxsize + 1) (fun volume loss c next => do
    let height ← if linear then linearHeight s loss baseline else logHeight s loss baseline
    let width := round64 (.fin ((next - c : Int) : Rat))
    pure (round64 (volume + round64 (height * width)))) (complexities.zip losses) (.fin 0)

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
--         options.loss_scale == :linear,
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
    (maxsize : Int) (baseline : JF) (linear : Bool) (s : HeightServices) :
    ExceptT JlError (StateM S) ScalarPayload := do
  let popSizes ← pops.flatten.mapM complexity
  let front := (SymReg.HofMig.calculatePareto hall fresh).1
  let losses := front.map Member.loss
  let sizes ← front.mapM complexity
  let minLoss ← ExceptT.mk fun s =>
    (match front.getLast? with | none => convertLoss .posInf | some m => .ok m.loss, s)
  let area ← ExceptT.mk fun state => (paretoVolume losses sizes maxsize baseline linear s, state)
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
    (render : Member → String) convertLoss maxsize baseline linear s,
  let front := (SymReg.HofMig.calculatePareto hall fresh).1
  let observed := ((logScalars pops hall fresh (observedComplexity size)
    (fun m => .ok (render m)) convertLoss maxsize baseline linear s).run [])
  observed.2 = (pops.flatten ++ front).map (fun m => (m.objectId,size m)) ∧
  (front = [] → ∀ e, convertLoss .posInf = .error e → observed.1 = .error e) ∧
  ∀ out, observed.1 = .ok out →
    out.populationComplexities = pops.flatten.map size ∧
    (∀ key, out.equations key =
      ((front.filter (fun m => size m == key)).getLast?).map
        (fun (m : Member) => (m.loss, render m)))

def volumeBoundary : Prop := ∀ maxsize baseline linear s,
  paretoVolume [] [] maxsize baseline linear s = .ok (.fin 0) ∧
  ∀ losses sizes, losses.length ≠ sizes.length →
    paretoVolume losses sizes maxsize baseline linear s =
      .error (.dimensionMismatch "eachindex: arrays have different indices")

theorem volumeBoundary_holds : volumeBoundary := by
  intro maxsize baseline linear s
  refine ⟨rfl, ?_⟩
  intro losses sizes h
  simp [paretoVolume, h]
  rfl

/-- Fronts list the successive improvements, in order of increasing complexity. -/
abbrev Front := List (Nat × Rat)

def validFront (n : Nat) (xs : Front) : Prop :=
  (∀ p ∈ xs, 1 ≤ p.1 ∧ p.1 ≤ n) ∧
  xs.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2)

/-- Last affordable step, hence the running minimum on a valid front. -/
def bestAt (k : Nat) : Front → Option Rat
  | [] => none
  | (c, x) :: xs => if c ≤ k then (bestAt k xs).or (some x) else none

def exactVolume (h : Rat → Rat) (n : Nat) (xs : Front) : Rat :=
  foldSteps (m := Id) (n + 1) (fun v x c next => v + h x * ((next - c : Nat) : Rat)) xs 0

private def heightAt (h : Rat → Rat) (xs : Front) (k : Nat) : Rat :=
  ((bestAt k xs).map h).getD 0

private def sumTo (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | k + 1 => sumTo f k + f (k + 1)

private theorem headContribution (h : Rat → Rat) (n c : Nat) (x : Rat) (xs : Front)
    (hc : 1 ≤ c) (next : Nat) (hn : next = (xs.head?.map Prod.fst).getD (n + 1))
    (ordered : c < next) (j : Nat) (hj : j ≤ n) :
    sumTo (heightAt h ((c, x) :: xs)) j =
      h x * ((min (j + 1) next - c : Nat) : Rat) + sumTo (heightAt h xs) j := by
  induction j with
  | zero =>
    have : min 1 next - c = 0 := by omega
    simp [sumTo, this, Rat.add_zero]
  | succ j ih =>
    rw [sumTo, sumTo, ih (by omega)]
    by_cases active : c ≤ j + 1 ∧ j + 1 < next
    · have width : min (j + 1 + 1) next - c = min (j + 1) next - c + 1 := by omega
      have empty : bestAt (j + 1) xs = none := by
        cases xs with
        | nil => rfl
        | cons p ps =>
          simp at hn
          simp [bestAt, show ¬ p.1 ≤ j + 1 by omega]
      simp [width, heightAt, bestAt, active.1, empty, Rat.natCast_add, Rat.mul_add]
      grind
    · have width : min (j + 1 + 1) next - c = min (j + 1) next - c := by omega
      have same : bestAt (j + 1) ((c,x) :: xs) = bestAt (j + 1) xs := by
        cases xs with
        | nil =>
          simp at hn
          simp [bestAt, show ¬ c ≤ j + 1 by omega]
        | cons p ps =>
          simp at hn
          by_cases hp : p.1 ≤ j + 1
          · have hc' : c ≤ j + 1 := by omega
            simp [bestAt, hp, hc']
          · simp [bestAt, hp, show ¬ c ≤ j + 1 by omega]
      simp only [width, heightAt, same, Rat.add_assoc]

private theorem fold_eq_sum (h : Rat → Rat) (n : Nat) (xs : Front) (valid : validFront n xs)
    (acc : Rat) :
    foldSteps (m := Id) (n + 1) (fun v x c next => v + h x * ((next - c : Nat) : Rat)) xs acc =
      acc + sumTo (heightAt h xs) n := by
  induction xs generalizing acc with
  | nil =>
    have zero : ∀ j, sumTo (heightAt h []) j = 0 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => simp [sumTo, ih, heightAt, bestAt, Rat.add_zero]
    rw [zero, Rat.add_zero]
    rfl
  | cons p xs ih =>
    rcases p with ⟨c,x⟩
    obtain ⟨bounds, order⟩ := valid
    rw [List.pairwise_cons] at order
    have hc := bounds (c,x) (by simp)
    have tail : validFront n xs := ⟨fun a ha => bounds a (by simp [ha]), order.2⟩
    let next := (xs.head?.map Prod.fst).getD (n + 1)
    have interval : c < next ∧ next ≤ n + 1 := by
      cases xs with
      | nil => exact ⟨Nat.lt_succ_of_le hc.2, Nat.le_refl _⟩
      | cons a as =>
        exact ⟨(order.1 a (by simp)).1, Nat.le_succ_of_le (bounds a (by simp)).2⟩
    change foldSteps (m := Id) (n + 1) _ xs (acc + h x * ((next - c : Nat) : Rat)) = _
    rw [ih tail, headContribution h n c x xs hc.1 next rfl interval.1 n (Nat.le_refl _),
      Nat.min_eq_right interval.2, Rat.add_assoc]

/-- The widths telescope to one contribution per affordable complexity, including n. -/
theorem exactVolume_eq_sum (h : Rat → Rat) (n : Nat) (xs : Front) (valid : validFront n xs) :
    exactVolume h n xs = sumTo (heightAt h xs) n := by
  exact (fold_eq_sum h n xs valid 0).trans (Rat.zero_add _)

/-- No equation ranks below any finite loss. -/
def improves (old new : Option Rat) : Prop :=
  match old, new with
  | none, some _ => True
  | some x, some y => y < x
  | _, _ => False

private theorem sum_order (f g : Nat → Rat) (n : Nat)
    (hle : ∀ k, 1 ≤ k → k ≤ n → f k ≤ g k) :
    sumTo f n ≤ sumTo g n ∧
      ((∃ k, 1 ≤ k ∧ k ≤ n ∧ f k < g k) → sumTo f n < sumTo g n) := by
  induction n with
  | zero =>
    refine ⟨Rat.le_refl, ?_⟩
    rintro ⟨k,hk,hn,_⟩
    omega
  | succ n ih =>
    obtain ⟨weak, strict⟩ := ih (fun k hk hn => hle k hk (by omega))
    have last := hle (n+1) (by omega) (by omega)
    rw [sumTo, sumTo]
    constructor
    · grind
    · rintro ⟨k,hk,hn,lt⟩
      by_cases he : k = n+1
      · subst k
        grind
      · have := strict ⟨k,hk,by omega,lt⟩
        grind

/-- Exact arithmetic only. Both fronts use the same positive, strictly decreasing
height; the claim does not cover Float64 rounding, overflow, or nonfinite inputs. -/
def volumeMonotone : Prop := ∀ (h : Rat → Rat) (n : Nat) (old new : Front),
  (∀ x, 0 < h x) → (∀ x y, x < y → h y < h x) →
  validFront n old → validFront n new →
  (∀ k, 1 ≤ k → k ≤ n → bestAt k old = bestAt k new ∨ improves (bestAt k old) (bestAt k new)) →
  exactVolume h n old ≤ exactVolume h n new ∧
    ((∃ k, 1 ≤ k ∧ k ≤ n ∧ improves (bestAt k old) (bestAt k new)) →
      exactVolume h n old < exactVolume h n new)

theorem volumeMonotone_holds : volumeMonotone := by
  intro h n old new pos dec vo vn better
  rw [exactVolume_eq_sum h n old vo, exactVolume_eq_sum h n new vn]
  have strict (k : Nat) (hi : improves (bestAt k old) (bestAt k new)) :
      heightAt h old k < heightAt h new k := by
    unfold heightAt
    cases ho : bestAt k old <;> cases hn : bestAt k new <;>
      simp [ho, hn, improves] at hi ⊢
    · exact pos _
    · exact dec _ _ hi
  have weak (k : Nat) (hk : 1 ≤ k) (hn : k ≤ n) : heightAt h old k ≤ heightAt h new k := by
    rcases better k hk hn with eq | hi
    · unfold heightAt
      rw [eq]
      exact Rat.le_refl
    · exact Rat.le_of_lt (strict k hi)
  obtain ⟨le,lt⟩ := sum_order _ _ n weak
  refine ⟨le, ?_⟩
  rintro ⟨k,hk,hn,hi⟩
  exact lt ⟨k,hk,hn,strict k hi⟩

private def exampleHeight (x : Rat) : Rat := if x < 0 then 1 - x else 1 / (1 + x)

example : exactVolume exampleHeight 3 [(2,1)] < exactVolume exampleHeight 3 [(1,1),(3,0)] := by
  have pos : ∀ x, 0 < exampleHeight x := by
    intro x
    unfold exampleHeight
    split
    · grind
    · rw [Rat.lt_div_iff (by grind)]
      grind
  have dec : ∀ x y, x < y → exampleHeight y < exampleHeight x := by
    intro x y lt
    unfold exampleHeight
    split <;> split
    · grind
    · grind
    · rw [Rat.div_lt_iff (by grind)]
      have := Rat.mul_lt_mul_of_pos_right (show 1 < 1 - x by grind) (show 0 < 1 + y by grind)
      grind
    · rw [Rat.div_lt_iff (by grind)]
      have hp : 0 < 1 / (1 + x) := by rw [Rat.lt_div_iff (by grind)]; grind
      have hm := Rat.mul_lt_mul_of_pos_left (show 1 + x < 1 + y by grind) hp
      rwa [Rat.div_mul_cancel (by grind)] at hm
  have better : ∀ k, 1 ≤ k → k ≤ 3 →
      bestAt k [(2,1)] = bestAt k [(1,1),(3,0)] ∨
      improves (bestAt k [(2,1)]) (bestAt k [(1,1),(3,0)]) := by
    intro k lo hi
    have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp +decide [bestAt, improves]
  exact (volumeMonotone_holds exampleHeight 3 [(2,1)] [(1,1),(3,0)] pos dec
    (by simp [validFront]) (by simp [validFront]; decide) better).2
      ⟨3, by simp +decide [bestAt, improves]⟩

end SymReg.Infra
