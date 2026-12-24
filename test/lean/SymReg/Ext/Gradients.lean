import SymReg.ConstOpt.TemplateBridge

namespace SymReg.Ext
open DynExpr
open SymReg.ConstOpt

/-- `settings` identifies all reverse-mode options other than runtime activity. -/
structure EnzymeReverseMode where
  settings : Nat
  runtimeActivity : Bool

inductive EnzymeMode where
  | defaultMode
  | reverse (mode : EnzymeReverseMode)
  | unsupported (display : String)

structure EnzymePrepared (H : Type) where
  tree : H
  explicitMode : Option EnzymeReverseMode

-- Source: ext/SymbolicRegressionEnzymeExt.jl:18-28
/-
function GradEvaluator(f::F, backend::AE) where {F<:Evaluator,AE<:AutoEnzyme}
    if !isnothing(backend.mode) && !(backend.mode isa ReverseMode)
        throw(
            ArgumentError(
                "Unsupported Enzyme mode `$(backend.mode)`: only reverse modes (`ReverseMode`) are supported.",
            ),
        )
    end
    storage_tree = make_zero(f.tree)
    return GradEvaluator(f, nothing, backend, (; storage_tree))
end
-/
def prepareEnzyme {H W : Type} (makeZero : H → Effect W H) (mode : EnzymeMode)
    (tree : H) : Effect W (EnzymePrepared H) := do
  let explicitMode : Option EnzymeReverseMode ← match mode with
    | .defaultMode => pure none
    | .reverse m => pure (some m)
    | .unsupported name => failEffect (.argumentError
        s!"Unsupported Enzyme mode `{name}`: only reverse modes (`ReverseMode`) are supported.")
  let shadow ← makeZero tree
  pure ⟨shadow, explicitMode⟩

-- Source: ext/SymbolicRegressionEnzymeExt.jl:43
--     mode = set_runtime_activity(something(g.backend.mode, Reverse))
def enzymeMode {H : Type} (g : EnzymePrepared H) (defaultReverse : EnzymeReverseMode) :
    EnzymeReverseMode :=
  let mode := g.explicitMode.getD defaultReverse
  { mode with runtimeActivity := true }

def enzymeModes : Prop :=
  ∀ (H W : Type) (makeZero : H → Effect W H) tree w name (requested defaultReverse : EnzymeReverseMode),
    prepareEnzyme makeZero (.unsupported name) tree w =
      (.error (.argumentError
        s!"Unsupported Enzyme mode `{name}`: only reverse modes (`ReverseMode`) are supported."), w) ∧
    ∀ shadow after, makeZero tree w = (.ok shadow, after) →
      (∃ g, prepareEnzyme makeZero .defaultMode tree w = (.ok g, after) ∧
        g.tree = shadow ∧ enzymeMode g defaultReverse = ⟨defaultReverse.settings, true⟩) ∧
      (∃ g, prepareEnzyme makeZero (.reverse requested) tree w = (.ok g, after) ∧
        g.tree = shadow ∧ enzymeMode g defaultReverse = ⟨requested.settings, true⟩)

theorem enzymeModes_holds : enzymeModes := by
  intro H W makeZero tree w name requested defaultReverse
  refine ⟨rfl, ?_⟩
  intro shadow after hz
  exact ⟨⟨⟨shadow, none⟩, by simp [prepareEnzyme, hz], rfl, rfl⟩,
    ⟨⟨shadow, some requested⟩, by simp [prepareEnzyme, hz], rfl, rfl⟩⟩

example :
    let makeZero : Nat → Effect Nat Nat := fun n => do
      modifyEffect (· + 1)
      pure (n + 1)
    prepareEnzyme makeZero (.unsupported "Forward") 3 0 =
    (.error (.argumentError "Unsupported Enzyme mode `Forward`: only reverse modes (`ReverseMode`) are supported."), 0) ∧
    (∃ g, prepareEnzyme makeZero .defaultMode 3 0 = (.ok g, 1) ∧
      enzymeMode g ⟨2, false⟩ = ⟨2, true⟩) ∧
    (∃ g, prepareEnzyme makeZero (.reverse ⟨7, false⟩) 3 0 = (.ok g, 1) ∧
      enzymeMode g ⟨2, false⟩ = ⟨7, true⟩) :=
  ⟨rfl, ⟨⟨4, none⟩, rfl, rfl⟩, ⟨⟨4, some ⟨7, false⟩⟩, rfl, rfl⟩⟩

/-- Disjoint storage depends on the external `make_zero` allocation law. -/
def enzymePreparation : Prop :=
  ∀ (W : Type) (makeZero : List Nat → Effect W (List Nat)) mode tree w g after,
    prepareEnzyme makeZero mode tree w = (.ok g, after) → ∀ a ∈ g.tree, a ∉ tree

-- Source: ext/SymbolicRegressionEnzymeExt.jl:30-33
/-
function evaluator(tree, dataset, options, output)
    output[] = eval_loss(tree, dataset, options; regularization=false)
    return nothing
end
-/
def enzymeEvaluator {C H R : Type} (e : Evaluator C H R) (convertLoss : JF → Jl C) (output : C)
    (s : EvalState C H) : Jl Unit × (EvalState C H × C) :=
  match callContext e false s with
  | (.ok loss, after) =>
    match convertLoss loss with
    | .ok value => (.ok (), (after, value))
    | .error err => (.error err, (after, output))
  | (.error err, after) => (.error err, (after, output))

def enzymeObjectiveAgreement : Prop :=
  ∀ (C H R : Type) (e : Evaluator C H R) (convertLoss : JF → Jl C) x (s written : EvalState C H) output,
    written.context = none →
    writeParameters e x s = (.ok (), written) →
    let (loss, after) := evaluate e false x s
    enzymeEvaluator e convertLoss output written = match loss with
      | .ok raw => match convertLoss raw with
        | .ok value => (.ok (), (after, value))
        | .error err => (.error err, (after, output))
      | .error err => (.error err, (after, output))

theorem enzymeObjectiveAgreement_holds : enzymeObjectiveAgreement := by
  intro C H R e convertLoss x s written output _ hs
  simp only [evaluate, effect_bind, hs, enzymeEvaluator]
  rcases callContext e false written with ⟨loss, after⟩
  cases loss <;> rfl

example : ({ heap := (), log := [.write 0 [JF.fin 1]] } : EvalState JF Unit).context = none := rfl

/-- The evaluator is the single fixed callback; other primals and shadows
are identified by their addresses. -/
inductive EnzymeArg (A : Type) where
  | const (primal : A)
  | duplicated (primal shadow : A)

structure EnzymeArgs where
  mode : EnzymeReverseMode
  evaluator : EnzymeArg Unit
  tree : EnzymeArg Nat
  dataset : EnzymeArg Nat
  options : EnzymeArg Nat
  output : EnzymeArg Nat

inductive EnzymeCall (C R : Type) where
  | write (tree : Nat) (x : List C) (refs : R)
  | resetTree (tree : Nat)
  | allocate (value : C)
  | reverse (stacksize : Nat) (args : EnzymeArgs)
  | extract (shadowTree tree : Nat) (refs : R)
  | broadcast (buffer : Nat) (values : List C)
  | readOutput (cell : Nat)

structure EnzymeServices (C R W : Type) where
  paramSet : Nat → List C → R → Effect W Unit
  remakeZero : Nat → Effect W Unit
  allocate : C → Effect W Nat
  defaultReverse : EnzymeReverseMode
  reverse : Nat → EnzymeArgs → Effect W Unit
  extract : Nat → Nat → R → Effect W (List C)
  broadcast : Nat → List C → Effect W Unit
  readOutput : Nat → Effect W C

private def enzymeCall {C R W A : Type} (event : EnzymeCall C R) (act : Effect W A) :
    Effect (W × List (EnzymeCall C R)) A := fun (w, events) =>
  let (r, w') := act w
  (r, (w', events ++ [event]))

abbrev enzymeStackSize : Nat := 32 * 1024 * 1024

private def enzymeWrite {C R W : Type} (paramSet : Nat → List C → R → Effect W Unit)
    (tree : Nat) (x : List C) (refs : R) :=
  enzymeCall (.write tree x refs) (paramSet tree x refs)

-- Source: ext/SymbolicRegressionEnzymeExt.jl:37-69
/-
function (g::GradEvaluator{<:Any,<:AutoEnzyme})(_, G, x::AbstractVector{T}) where {T}
    set_optimizable_parameters!(g.e.tree, x, g.e.refs)
    remake_zero!(g.extra.storage_tree)

    output = [zero(T)]
    doutput = [one(T)]
    mode = set_runtime_activity(something(g.backend.mode, Reverse))

    with_stacksize(32 * 1024 * 1024) do
        autodiff(
            mode,
            Const(evaluator),
            Duplicated(g.e.tree, g.extra.storage_tree),
            Const(g.e.ctx.dataset),
            Const(g.e.ctx.options),
            Duplicated(output, doutput),
        )
    end

    if G !== nothing
        extracted_gradient = extract_optimizable_gradient(
            g.extra.storage_tree, g.e.tree, g.e.refs
        )
        length(extracted_gradient) != length(G) && throw(
            DimensionMismatch(
                "extracted $(length(extracted_gradient)) parameter gradients for " *
                "an optimization vector of length $(length(G))",
            ),
        )
        G .= extracted_gradient
    end
    return output[]
end
-/
def enzymeRun {C R W : Type} [Zero C] [OfNat C 1] (f : EnzymeServices C R W)
    (tree dataset options : Nat) (refs : R) (g : EnzymePrepared Nat)
    (x : List C) : Effect (W × List (EnzymeCall C R)) Nat := do
  enzymeWrite f.paramSet tree x refs
  enzymeCall (.resetTree g.tree) (f.remakeZero g.tree)
  let output ← enzymeCall (.allocate 0) (f.allocate 0)
  let seed ← enzymeCall (.allocate 1) (f.allocate 1)
  let args : EnzymeArgs := ⟨enzymeMode g f.defaultReverse, .const (),
    .duplicated tree g.tree, .const dataset, .const options, .duplicated output seed⟩
  enzymeCall (.reverse enzymeStackSize args) (f.reverse enzymeStackSize args)
  pure output

def enzymeGradient {C R W : Type} [Zero C] [OfNat C 1] (f : EnzymeServices C R W)
    (tree dataset options : Nat) (refs : R) (g : EnzymePrepared Nat)
    (buffer : Option (Nat × Nat)) (x : List C) : Effect (W × List (EnzymeCall C R)) C := do
  let output ← enzymeRun f tree dataset options refs g x
  if let some (dest, n) := buffer then
    let values ← enzymeCall (.extract g.tree tree refs) (f.extract g.tree tree refs)
    if values.length ≠ n then
      failEffect (.dimensionMismatch
        s!"extracted {values.length} parameter gradients for an optimization vector of length {n}")
    enzymeCall (.broadcast dest values) (f.broadcast dest values)
  enzymeCall (.readOutput output) (f.readOutput output)

private theorem enzymeRunRouting {C R W : Type} [Zero C] [OfNat C 1]
    (f : EnzymeServices C R W) (tree dataset options : Nat) (refs : R) (g : EnzymePrepared Nat)
    (x : List C) (w : W) (events : List (EnzymeCall C R)) (output : Nat)
    (out : W × List (EnzymeCall C R))
    (h : enzymeRun f tree dataset options refs g x (w, events) = (.ok output, out)) :
    ∃ seed, out.2 = events ++
      [.write tree x refs, .resetTree g.tree, .allocate 0, .allocate 1,
       .reverse (32 * 1024 * 1024) ⟨enzymeMode g f.defaultReverse, .const (),
         .duplicated tree g.tree, .const dataset, .const options, .duplicated output seed⟩] := by
  rcases h1 : f.paramSet tree x refs w with ⟨r1, w1⟩
  cases r1 <;> simp [enzymeRun, enzymeWrite, enzymeCall, h1] at h
  rcases h2 : f.remakeZero g.tree w1 with ⟨r2, w2⟩
  cases r2 <;> simp [h2] at h
  rcases ho : f.allocate 0 w2 with ⟨outCell, wOut⟩
  cases outCell with
  | error err => simp [ho] at h
  | ok cell =>
    rcases hd : f.allocate 1 wOut with ⟨seedCell, wSeed⟩
    cases seedCell with
    | error err => simp [ho, hd] at h
    | ok seed =>
      simp [ho, hd] at h
      rcases hr : f.reverse enzymeStackSize
          ⟨enzymeMode g f.defaultReverse, .const (), .duplicated tree g.tree,
            .const dataset, .const options, .duplicated cell seed⟩ wSeed with ⟨r, wRev⟩
      cases r <;> simp [hr] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨seed, by simp⟩

def enzymeGradientRouting : Prop :=
  ∀ (C R W : Type) [Zero C] [OfNat C 1] (f : EnzymeServices C R W),
    ∀ tree dataset options refs (g : EnzymePrepared Nat) dest n x w events value out,
    enzymeGradient f tree dataset options refs g (some (dest, n)) x (w, events) =
      (.ok value, out) →
    ∃ output seed, ∃ values : List C, values.length = n ∧ out.2 = events ++
      [.write tree x refs, .resetTree g.tree, .allocate 0, .allocate 1,
       .reverse (32 * 1024 * 1024) ⟨enzymeMode g f.defaultReverse, .const (),
         .duplicated tree g.tree, .const dataset, .const options, .duplicated output seed⟩,
       .extract g.tree tree refs, .broadcast dest values, .readOutput output] ∧
      ∃ beforeRead, f.readOutput output beforeRead = (.ok value, out.1)

theorem enzymeGradientRouting_holds : enzymeGradientRouting := by
  intro C R W _ _ f tree dataset options refs g dest n x w events value out h
  rcases hr : enzymeRun f tree dataset options refs g x (w, events) with ⟨r, wRev, evRev⟩
  cases r with
  | error _ => simp [enzymeGradient, hr] at h
  | ok output =>
    obtain ⟨seed, he⟩ := enzymeRunRouting f tree dataset options refs g x w events output _ hr
    change evRev = _ at he
    rcases hx : f.extract g.tree tree refs wRev with ⟨rx, wX⟩
    cases rx with
    | error _ => simp [enzymeGradient, hr, enzymeCall, hx] at h
    | ok values =>
      by_cases hlen : values.length = n
      · simp [enzymeGradient, hr, enzymeCall, hx, hlen] at h
        rcases hb : f.broadcast dest values wX with ⟨rb, wB⟩
        cases rb <;> simp [hb] at h
        rcases ho : f.readOutput output wB with ⟨ro, wO⟩
        cases ro with
        | error _ => simp [ho] at h
        | ok _ =>
          simp only [ho, Except.ok.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨output, seed, values, hlen, by simp [he, List.append_assoc], wB, ho⟩
      · simp [enzymeGradient, hr, enzymeCall, hx, hlen] at h

def enzymeGradientLength : Prop :=
  ∀ (C R W : Type) [Zero C] [OfNat C 1] (f : EnzymeServices C R W),
    ∀ tree dataset options refs (g : EnzymePrepared Nat) dest n x start output w events values after,
    enzymeRun f tree dataset options refs g x start = (.ok output, (w, events)) →
    f.extract g.tree tree refs w = (.ok values, after) → values.length ≠ n →
    enzymeGradient f tree dataset options refs g (some (dest, n)) x start =
      (.error (.dimensionMismatch
        s!"extracted {values.length} parameter gradients for an optimization vector of length {n}"),
       (after, events ++ [.extract g.tree tree refs]))

theorem enzymeGradientLength_holds : enzymeGradientLength := by
  intro C R W _ _ f tree dataset options refs g dest n x start output w events values after hr hx hn
  simp [enzymeGradient, hr, enzymeCall, hx, hn]

def enzymeNoBuffer : Prop :=
  ∀ (C R W : Type) [Zero C] [OfNat C 1] (f : EnzymeServices C R W),
    ∀ tree dataset options refs (g : EnzymePrepared Nat) x w events value out,
    enzymeGradient f tree dataset options refs g none x (w, events) = (.ok value, out) →
    ∃ output seed, out.2 = events ++
      [.write tree x refs, .resetTree g.tree, .allocate 0, .allocate 1,
       .reverse (32 * 1024 * 1024) ⟨enzymeMode g f.defaultReverse, .const (),
         .duplicated tree g.tree, .const dataset, .const options, .duplicated output seed⟩,
       .readOutput output] ∧
      ∃ beforeRead, f.readOutput output beforeRead = (.ok value, out.1)

theorem enzymeNoBuffer_holds : enzymeNoBuffer := by
  intro C R W _ _ f tree dataset options refs g x w events value out h
  rcases hr : enzymeRun f tree dataset options refs g x (w, events) with ⟨r, wRev, evRev⟩
  cases r with
  | error _ => simp [enzymeGradient, hr] at h
  | ok output =>
    obtain ⟨seed, he⟩ := enzymeRunRouting f tree dataset options refs g x w events output _ hr
    change evRev = _ at he
    rcases ho : f.readOutput output wRev with ⟨ro, wO⟩
    cases ro with
    | error _ => simp [enzymeGradient, hr, enzymeCall, ho] at h
    | ok _ =>
      simp [enzymeGradient, hr, enzymeCall, ho] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨output, seed, by simp [he, List.append_assoc], wRev, ho⟩

example :
    let f : EnzymeServices Nat Nat Nat :=
      { paramSet := fun _ _ _ => pure (), remakeZero := fun _ => pure (),
        allocate := fun n => pure (10 + n), defaultReverse := ⟨2, false⟩,
        reverse := fun _ _ => modifyEffect (· + 1), extract := fun _ _ _ => pure [7],
        broadcast := fun _ _ => modifyEffect (· + 1), readOutput := fun _ => inspectEffect id }
    let call := fun buffer => enzymeGradient f 1 2 3 4 ⟨5, none⟩ buffer [6] (0, [])
    (call (some (8, 1))).1 = .ok 2 ∧ (call none).1 = .ok 1 ∧
    (call (some (8, 2))).1 = .error (.dimensionMismatch
      "extracted 1 parameter gradients for an optimization vector of length 2") :=
  ⟨rfl, rfl, rfl⟩

inductive TaskCall (A : Type) where
  | create (f : Unit → Jl A) (stacksize : Int)
  | schedule (task : Nat)
  | fetch (task : Nat)

-- Source: ext/SymbolicRegressionEnzymeExt.jl:35
-- with_stacksize(f::F, n) where {F} = fetch(schedule(Task(f, n)))
def withStacksize {A : Type} (create : (Unit → Jl A) → Int → Jl Nat)
    (schedule : Nat → Jl Nat) (fetch : Nat → Jl A)
    (f : Unit → Jl A) (n : Int) : Jl A × List (TaskCall A) :=
  match create f n with
  | .error e => (.error e, [.create f n])
  | .ok task =>
    match schedule task with
    | .error e => (.error e, [.create f n, .schedule task])
    | .ok scheduled => (fetch scheduled, [.create f n, .schedule task, .fetch scheduled])

def stacksizeRouting : Prop :=
  ∀ (A : Type) create schedule (fetch : Nat → Jl A) f n,
    (∀ err, create f n = .error err →
      withStacksize create schedule fetch f n = (.error err, [.create f n])) ∧
    (∀ task err, create f n = .ok task → schedule task = .error err →
      withStacksize create schedule fetch f n = (.error err, [.create f n, .schedule task])) ∧
    ∀ task scheduled, create f n = .ok task → schedule task = .ok scheduled →
      withStacksize create schedule fetch f n =
        (fetch scheduled, [.create f n, .schedule task, .fetch scheduled])

theorem stacksizeRouting_holds : stacksizeRouting := by
  intro A create schedule fetch f n
  exact ⟨fun err h => by simp [withStacksize, h],
    fun task err h h' => by simp [withStacksize, h, h'],
    fun task scheduled h h' => by simp [withStacksize, h, h']⟩

section Template
open SymReg.Templates

/-- The built-in template specialization of the setter at
`ext/SymbolicRegressionEnzymeExt.jl:38`, `src/TemplateExpression.jl:499-508`.
Keep the heap even when the setter throws after a partial write. -/
def enzymeTemplateWrite {T V : Type} (_root : Nat) (values : List T) (refs : TOptRefs) :
    Effect (TConst T V) Unit := fun x =>
  match optSet x values refs with
  | .ok () state => (.ok (), state)
  | .err error state => (.error error, state)

def enzymeOptimizableHooks : Prop :=
  ∀ (T V : Type) fuel root (x : TConst T V) original refs (values : List T) events,
    (templateHooks T fuel).get root x = .ok (original, refs) →
    values.length = original.length →
    enzymeWrite enzymeTemplateWrite root values refs (x, events) =
      let log := events ++ [.write root values refs]
      match templateSet x values refs.scalarRefs with
      | .ok () state => (.ok (), (state, log))
      | .err err state => (.error err, (state, log))

theorem enzymeOptimizableHooks_holds : enzymeOptimizableHooks := by
  intro T V fuel root x original refs values events hg hl
  have hlen := (optGet_ok fuel x original refs hg).2
  simp only [enzymeWrite, enzymeCall, enzymeTemplateWrite, optSet, ite_eq_left (hl.trans hlen.symm)]
  cases templateSet x values refs.scalarRefs <;> rfl

example :
    let refs : TOptRefs := ⟨[⟨1, [0]⟩], 3⟩
    let values : List JF := [.fin 4, .fin 5, .fin 6]
    (templateHooks JF 2).get 7 xTwoParams = .ok ([.fin 2, .fin 5, .fin 7], refs) ∧
    ∃ out, enzymeWrite enzymeTemplateWrite 7 values refs (xTwoParams, []) =
      (.ok (), (out, [.write 7 values refs])) ∧
      (templateHooks JF 2).get 7 out = .ok (values, refs) := ⟨rfl, _, rfl, rfl⟩

end Template

/-- `ext/SymbolicRegressionMooncakeExt.jl:13-21`. Zip stops at the shorter
sequence; NoTangent is an assertion failure. Inner extraction remains arbitrary. -/
def mooncakeTrees {G T : Type} (extract : G → Nat → Jl (List T)) :
    List (Option G) → List Nat → Jl (List T)
  | some g :: gs, root :: roots => do
      let values ← extract g root
      let rest ← mooncakeTrees extract gs roots
      pure (values ++ rest)
  | none :: _, _ :: _ => .error (.assertionError "Unexpected input type: NoTangent")
  | _, _ => pure []

/-- Parameter tangents' _data order, lines 23-35. The primal parameter
is used only by zip, not to select/reorder any gradient coordinate. -/
def mooncakeParams {T : Type} : List (Option (List T)) → List (List T) → Jl (List T)
  | some values :: gs, _ :: ps => do
      let rest ← mooncakeParams gs ps
      pure (values ++ rest)
  | none :: _, _ :: _ => .error (.assertionError "Unexpected input type: NoTangent")
  | _, _ => pure []

/-- Sequential packing into undef output at lines 10-12,19-20,32-37.
Unwritten slots remain uninitialized; a write past the allocated count under
@inbounds has undefined behavior. Numeric scalar slots reuse DE's scalar value type. -/
def mooncakePack {T : Type} (n : Nat) (values : List T) : Jl (List (Option T)) :=
  if values.length ≤ n then
    .ok (values.map some ++ List.replicate (n - values.length) none)
  else .error (.undefinedBehavior "gradient packing past scalar count")

/-- Template extraction, lines 7-38. count_scalar_constants is the allocated
capacity; all inner gradients precede all parameter gradients. -/
def mooncakeTemplate {G T : Type} (extract : G → Nat → Jl (List T)) (n : Nat)
    (trees : List (Option G)) (roots : List Nat) (hasParams : Bool)
    (params : List (Option (List T))) (primalParams : List (List T)) : Jl (List (Option T)) := do
  let treeValues ← mooncakeTrees extract trees roots
  let paramValues ← if hasParams then mooncakeParams params primalParams else pure []
  mooncakePack n (treeValues ++ paramValues)

def mooncakePackingOrder : Prop :=
  ∀ (G T : Type) extract n (trees : List (Option G)) roots hasParams params primalParams tv pv,
    mooncakeTrees extract trees roots = .ok tv →
    (if hasParams then mooncakeParams params primalParams else pure []) = (.ok pv : Jl (List T)) →
    n = tv.length + pv.length →
    mooncakeTemplate extract n trees roots hasParams params primalParams = .ok ((tv ++ pv).map some)

theorem mooncakePackingOrder_holds : mooncakePackingOrder := by
  intro G T extract n trees roots hasParams params primalParams tv pv ht hp hn
  cases hasParams with
  | false =>
      have he : pv = [] := by simpa using hp.symm
      subst pv
      simp [mooncakeTemplate, ht, mooncakePack, hn]
  | true =>
      have he : mooncakeParams params primalParams = .ok pv := hp
      simp [mooncakeTemplate, ht, he, mooncakePack, hn]

example : mooncakeTrees (fun (_ : Unit) (_ : Nat) => (.ok [JF.fin 2] : Jl (List JF)))
      [some ()] [0] = .ok [JF.fin 2] ∧
    (if true then mooncakeParams [some [JF.fin 3]] [[JF.fin 0]] else pure []) =
      (.ok [JF.fin 3] : Jl (List JF)) ∧ 2 = [JF.fin 2].length + [JF.fin 3].length :=
  ⟨rfl, rfl, rfl⟩

def mooncakeNoTangent : Prop :=
  ∀ (G T : Type) (extract : G → Nat → Jl (List T)) gs root roots ps (p : List T) primalParams,
    mooncakeTrees extract (none :: gs) (root :: roots) = .error (.assertionError "Unexpected input type: NoTangent") ∧
    mooncakeParams (none :: ps) (p :: primalParams) = .error (.assertionError "Unexpected input type: NoTangent")

theorem mooncakeNoTangent_holds : mooncakeNoTangent := by
  unfold mooncakeNoTangent; intros; exact ⟨rfl, rfl⟩

/-- `ext/SymbolicRegressionMooncakeExt.jl:39-41`: exactly the .tree component
and get_tree(ex) are forwarded, without template parameters or another tangent. -/
def mooncakeComposable {E G T : Type} (getTree : E → Nat) (treeField : G → G)
    (extract : G → Nat → Jl (List T)) (gradient : G) (ex : E) :=
  extract (treeField gradient) (getTree ex)

def mooncakeComposableRouting : Prop :=
  ∀ (E G T : Type) getTree treeField (extract : G → Nat → Jl (List T)) gradient (ex : E),
    mooncakeComposable getTree treeField extract gradient ex = extract (treeField gradient) (getTree ex)

/-- For matching tangent/primal arity, zip preserves chunk order and every
scalar coordinate within each chunk, lines 13-35. Inner extracted gradients
are supplied as data here to isolate packing from external differentiation. -/
def mooncakeChunkOrder : Prop :=
  ∀ (T : Type) (chunks : List (List T)) roots (primalParams : List (List T)),
    chunks.length = roots.length → chunks.length = primalParams.length →
    mooncakeTrees (fun values _ => .ok values) (chunks.map some) roots = .ok chunks.flatten ∧
    mooncakeParams (chunks.map some) primalParams = .ok chunks.flatten

theorem mooncakeChunkOrder_holds : mooncakeChunkOrder := by
  intro T chunks
  induction chunks with
  | nil =>
      intro roots primalParams _ _
      cases roots <;> cases primalParams <;> exact ⟨rfl, rfl⟩
  | cons chunk chunks ih =>
      intro roots primalParams hr hp
      cases roots with
      | nil => simp at hr
      | cons root roots =>
        cases primalParams with
        | nil => simp at hp
        | cons p primalParams =>
          have h := ih roots primalParams (by simpa using hr) (by simpa using hp)
          simp [mooncakeTrees, mooncakeParams, h.1, h.2]

example : ([ [JF.fin 1], [JF.fin 2, .fin 3] ] : List (List JF)).length =
    [0, 1].length ∧
    ([ [JF.fin 1], [JF.fin 2, .fin 3] ] : List (List JF)).length =
      ([[], []] : List (List JF)).length := ⟨rfl, rfl⟩

end SymReg.Ext
