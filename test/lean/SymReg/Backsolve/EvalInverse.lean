import SymReg.Backsolve.Inverse
import DynExpr.Model.Tree
import DynExpr.Eval.Core

/-!
Model of `src/EvaluateInverse.jl`: masked inversion of a tree evaluation down to one node.

Trees are DE's pure `Tree JF` (plain `Node`, `preserve_sharing = false`). The inverted node is
identified by its path of one-based child indices from the root (`none` when the node is not
in the tree); for an alias-free tree this is the object identity tested by `===` at
`src/EvaluateInverse.jl:168,251`. The data matrix is the list of samples (`X[:, r]`).
Sibling subtrees use DE's constant-tree shortcut and `early_exit=false`
(`src/EvaluateInverse.jl:27-60,260-268`). The typed core evaluator returns `complete=true`
on normal return with `early_exit=false`; exceptions propagate. The dispatch also models
the `complete=false` branch. The buffer reset has no effect on the values.
-/

namespace SymReg.Backsolve
open DynExpr

/-- One sample: its feature values, one-based. -/
abbrev Row := List JF

/-- Operator enum: `ops[d - 1]` lists the degree-`d` operators, one-based. -/
abbrev Ops := List (List Op)

/-- Number of degree-`d` operators. -/
def nopsOf (ops : Ops) (d : Nat) : Nat := (ops[d - 1]?.getD []).length

/-- Operator selection of `inner_dispatch_degn_masked` (`src/EvaluateInverse.jl:186-223`):
with no operator of this degree it throws `ArgumentError`; otherwise `@nif` tests
`i == op_idx` for `i < nops` and falls through to operator `nops`. -/
def opDispatch (ops : Ops) (d o : Nat) : Jl Op :=
  if (ops[d - 1]?.getD []).length = 0 then
    throw (.argumentError "eval_inverse_tree_array cannot invert node degree with the configured operators.")
  else
    match (ops[d - 1]?.getD [])[(if 1 ≤ o ∧ o < (ops[d - 1]?.getD []).length then o
        else (ops[d - 1]?.getD []).length) - 1]? with
    | some op => pure op
    | none => throw .boundsError

/-- Availability may depend on the operator and position, but not on values in the
argument tuple. This is needed to characterize rows rejected by an incomplete inverse. -/
def StableInverseOps (L : Lib) (ops : Ops) : Prop :=
  ∀ (d o : Nat) (op : Op), 1 ≤ d → opDispatch ops d o = .ok op → StableInverseAvailability L op

/-- Feature access `X[i, row]`. -/
def featAt (row : Row) (i : Nat) : Jl JF :=
  if i = 0 then throw .boundsError
  else match row[i - 1]? with
    | some v => pure v
    | none => throw .boundsError

mutual
/-- Evaluation of a tree on one sample, children first (DE `eval_tree_array`). -/
def evalRow (L : Lib) (ops : Ops) (row : Row) : Tree JF → Jl JF
  | .const v => pure v
  | .feature i => featAt row i
  | .branch o cs => do
    let vs ← evalRows L ops row cs
    match (ops[cs.length - 1]?.getD [])[o - 1]? with
    | some op => op.eval L vs
    | none => throw .boundsError

/-- The children's values, left to right. -/
def evalRows (L : Lib) (ops : Ops) (row : Row) : List (Tree JF) → Jl (List JF)
  | [] => pure []
  | c :: cs => do
    let v ← evalRow L ops row c
    let vs ← evalRows L ops row cs
    pure (v :: vs)
end

-- Source: src/EvaluateInverse.jl:259–267; DE src/Evaluate.jl:315–328
-- elseif is_constant(tree)
--     const_result = dispatch_constant_tree(tree, operators, eval_context.early_exit)
--     return ResultOk(get_filled_array(eval_context.buffer, const_result.x, cX, axes(cX, 2)), true)
def evalArr (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) : Jl (List JF) :=
  if DynExpr.Eval.isConstant t then do
    let v ← evalRow L ops [] t
    pure (List.replicate X.length v)
  else X.mapM (fun row => evalRow L ops row t)

mutual
private theorem constantEvalRow (L : Lib) (ops : Ops) (row : Row) :
    ∀ t : Tree JF, DynExpr.Eval.isConstant t = true →
      evalRow L ops row t = evalRow L ops [] t
  | .const _, _ => rfl
  | .feature _, h => by simp [DynExpr.Eval.isConstant] at h
  | .branch _ cs, h => by
    simp only [DynExpr.Eval.isConstant] at h
    simp only [evalRow, constantEvalRows L ops row cs h]
private theorem constantEvalRows (L : Lib) (ops : Ops) (row : Row) :
    ∀ cs : List (Tree JF), DynExpr.Eval.isConstantL cs = true →
      evalRows L ops row cs = evalRows L ops [] cs
  | [], _ => rfl
  | c :: cs, h => by
    simp only [DynExpr.Eval.isConstantL, Bool.and_eq_true] at h
    simp only [evalRows, constantEvalRow L ops row c h.1, constantEvalRows L ops row cs h.2]
end

private theorem evalArr_ok {L : Lib} {ops : Ops} {X : List Row} {t : Tree JF} {out : List JF}
    (h : evalArr L ops X t = .ok out) : X.mapM (fun r => evalRow L ops r t) = .ok out := by
  unfold evalArr at h
  by_cases hc : DynExpr.Eval.isConstant t = true
  · rw [if_pos hc] at h
    cases hv : evalRow L ops [] t with
    | error e => simp [hv, bind, Except.bind] at h
    | ok v =>
      simp [hv, bind, Except.bind, pure, Except.pure] at h
      subst out
      have hv' (r : Row) : evalRow L ops r t = .ok v := (constantEvalRow L ops r t hc).trans hv
      induction X with
      | nil => rfl
      | cons r rs ih =>
        rw [List.mapM_cons, hv', ih, List.length_cons, List.replicate_succ]
        rfl
  · simpa [hc] using h

/-- `valid .&= isfinite.(x)` (`src/EvaluateInverse.jl:239,266,280`). -/
def andMask : List Bool → List JF → List Bool
  | b :: bs, v :: vs => (b && v.valid) :: andMask bs vs
  | _, _ => []

/-- Check children before `d` for the target, otherwise choose child `d`
(`src/EvaluateInverse.jl:248-255`). An unshared tree has at most one matching child. -/
private def childSlot (loc : Option (List Nat)) (d : Nat) : Nat :=
  match loc with
  | some (i :: _) => if 1 ≤ i ∧ i < d then i else d
  | _ => d

private def subLoc : Option (List Nat) → Nat → Option (List Nat)
  | some (j :: rest), i => if j = i then some rest else none
  | _, _ => none

/-- Visit siblings in order (`src/EvaluateInverse.jl:260-268`). An empty slot stands
for the selected child. An incomplete sibling ends the group without visiting later children. -/
private def evalSiblings {V : Type} (eval : Tree JF → Jl (Option V)) :
    List (Tree JF) → Nat → Jl (Option (List (Option V)))
  | [], _ => pure (some [])
  | c :: cs, i => do
    if i = 1 then
      return (← evalSiblings eval cs 0).map (none :: ·)
    else
      match ← eval c with
      | none => pure none
      | some v => return (← evalSiblings eval cs (i - 1)).map (some v :: ·)

private def evalSibling (L : Lib) (ops : Ops) (X : List Row) (c : Tree JF) :
    Jl (Option (List JF)) :=
  (evalArr L ops X c).map some

private def evalSiblingRow (L : Lib) (ops : Ops) (row : Row) (c : Tree JF) :
    Jl (Option JF) :=
  (evalRow L ops row c).map some

private def siblingRow (sibs : List (Option (List JF))) (r : Nat) : List (Option JF) :=
  sibs.map fun s => s.map (fun col => col.getD r .nan)

private def siblingMask (valid : List Bool) (sibs : List (Option (List JF))) : List Bool :=
  sibs.foldl (fun mask s => s.elim mask (andMask mask)) valid

/-- Argument tuple of `degn_invert!` at one row (`src/EvaluateInverse.jl:303`). -/
private def invArgs (sibs : List (Option (List JF))) (r : Nat) (yr : JF) : List JF :=
  (siblingRow sibs r).map (·.getD yr)

/-- `nothing` stops the loop with the rows already processed overwritten
(`src/EvaluateInverse.jl:297-310`). -/
private def degnInvertGo (L : Lib) (op : Op) (I : Nat) (sibs : List (Option (List JF))) :
    Nat → List JF → List JF → Jl (Bool × List JF)
  | _, done, [] => pure (true, done)
  | r, done, yr :: rest =>
    match approxInv L (route op I (invArgs sibs r yr)) with
    | none => pure (false, done ++ yr :: rest)
    | some g => g yr >>= fun v => degnInvertGo L op I sibs (r + 1) (done ++ [v]) rest

private def degnInvert (L : Lib) (op : Op) (I : Nat) (sibs : List (Option (List JF)))
    (y : List JF) : Jl (Bool × List JF) :=
  degnInvertGo L op I sibs 0 [] y

/-- Julia skips inversion on an all-false sibling mask for degree ≥ 2, but the unary
branch inverts before checking its mask (`src/EvaluateInverse.jl:236-290`). -/
private def arrayCase (L : Lib) (ev : Tree JF → Jl (Option (List JF))) (op : Op)
    (cs : List (Tree JF)) (i : Nat) (y : List JF) (valid : List Bool)
    (k : List JF → List Bool → Jl (List JF × List Bool)) : Jl (List JF × List Bool) := do
  match ← evalSiblings ev cs i with
  | none => pure (y, List.replicate y.length false)
  | some sibs =>
    let valid := siblingMask valid sibs
    if 1 < cs.length ∧ (valid.any id) = false then pure (y, valid)
    else
      let (complete, vals) ← degnInvert L op i sibs y
      if !complete then pure (vals, List.replicate y.length false)
      else
        let valid := andMask valid vals
        if valid.any id then k vals valid else pure (vals, valid)

/-- `_eval_inverse_tree_array_masked`, `inner_dispatch_degn_masked` and
`dispatch_degn_masked` (`src/EvaluateInverse.jl:158-291`). -/
def invM (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (loc : Option (List Nat))
    (y : List JF) (valid : List Bool) : Jl (List JF × List Bool) :=
  if loc = some [] then pure (y, valid)
  else match t with
  | .const _ | .feature _ => pure (y, List.replicate y.length false)
  | .branch o cs =>
    let i := childSlot loc cs.length
    match _hc : cs[i - 1]? with
    | none => pure (y, List.replicate y.length false)
    | some c => do
      let op ← opDispatch ops cs.length o
      arrayCase L (evalSibling L ops X) op cs i y valid (invM L ops X c (subLoc loc i))
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? _hc)
  simp_wf
  omega

/-- `eval_inverse_tree_array_masked(tree, X, operators, node, y)` for a plain `Node`
(`src/EvaluateInverse.jl:121-141`): starts from `copy(y)` and `isfinite.(y)`. -/
def evalInverseMasked (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF)
    (loc : Option (List Nat)) (y : List JF) : Jl (List JF × List Bool) :=
  invM L ops X t loc y (y.map JF.valid)

/-- `eval_inverse_tree_array` (`src/EvaluateInverse.jl:80-100`) and the internal
`_eval_inverse_tree_array` (`src/EvaluateInverse.jl:143-155`, whose `ResultOk` carries the
same pair): the masked values with `all(valid)`. -/
def evalInverse (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF)
    (loc : Option (List Nat)) (y : List JF) : Jl (List JF × Bool) :=
  evalInverseMasked L ops X t loc y >>= fun r => pure (r.1, r.2.all id)

/-! ## Row specification -/

private def rowStep (L : Lib) (op : Op) (i : Nat) (sibs : List (Option JF)) (y : JF)
    (k : JF → Jl (Option JF)) : Jl (Option JF) := do
  if !(sibs.all (Option.all JF.valid)) then return none
  match approxInv L (route op i (sibs.map (·.getD y))) with
  | none => pure none
  | some g =>
    let v ← g y
    if v.valid then k v else pure none

private def rowCase (L : Lib) (ops : Ops) (op : Op) (cs : List (Tree JF)) (i : Nat)
    (row : Row) (y : JF) (k : JF → Jl (Option JF)) : Jl (Option JF) := do
  match ← evalSiblings (evalSiblingRow L ops row) cs i with
  | none => pure none
  | some sibs => rowStep L op i sibs y k

/-- `some v` requires a finite value at every sibling evaluation and inverse step,
and reaching the selected node with value `v`. -/
def rowInv (L : Lib) (ops : Ops) (t : Tree JF) (loc : Option (List Nat)) (row : Row) (yv : JF) :
    Jl (Option JF) :=
  if loc = some [] then pure (some yv)
  else match t with
  | .const _ | .feature _ => pure none
  | .branch o cs =>
    let i := childSlot loc cs.length
    match _hc : cs[i - 1]? with
    | none => pure none
    | some c => do
      let op ← opDispatch ops cs.length o
      rowCase L ops op cs i row yv (rowInv L ops c (subLoc loc i) row)
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? _hc)
  simp_wf
  omega

/-- The row specification of the masked inversion: the target must be finite. -/
def rowSpec (L : Lib) (ops : Ops) (t : Tree JF) (loc : Option (List Nat)) (row : Row) (yv : JF) :
    Jl (Option JF) :=
  if yv.valid then rowInv L ops t loc row yv else pure none

/-- The mask is always sound relative to the row computation. The reverse implication
requires stable inverse availability, since a different row may stop the batch. -/
@[reducible] private def Spec (X : List Row) (stable : Prop) (R : Row → JF → Jl (Option JF))
    (y : List JF) (valid : List Bool) (vals : List JF) (mask : List Bool) : Prop :=
  vals.length = X.length ∧ mask.length = X.length ∧
  ∀ r, r < X.length →
    (mask.getD r false = true → valid.getD r false = true ∧
      R (X.getD r []) (y.getD r .nan) = .ok (some (vals.getD r .nan))) ∧
    (stable → valid.getD r false = true →
      (∃ v, R (X.getD r []) (y.getD r .nan) = .ok (some v)) → mask.getD r false = true)

/-! ## List lemmas -/

theorem andMask_length : ∀ (a : List Bool) (b : List JF), a.length = b.length →
    (andMask a b).length = a.length
  | [], [], _ => rfl
  | _ :: as, _ :: bs, h => by
    simp only [andMask, List.length_cons]
    rw [andMask_length as bs (by simpa using h)]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem andMask_getD : ∀ (a : List Bool) (b : List JF) (r : Nat), a.length = b.length →
    (andMask a b).getD r false = (a.getD r false && (b.getD r .nan).valid)
  | [], [], r, _ => by simp [andMask]
  | x :: as, v :: bs, r, h => by
    cases r with
    | zero => simp [andMask]
    | succ r =>
      simp only [andMask, List.getD_cons_succ]
      exact andMask_getD as bs r (by simpa using h)
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

theorem getD_of_any_false : ∀ (l : List Bool) (r : Nat), l.any id = false → l.getD r false = false
  | [], r, _ => by simp
  | b :: bs, r, h => by
    simp only [List.any_cons, id, Bool.or_eq_false_iff] at h
    cases r with
    | zero => simpa using h.1
    | succ r => simpa using getD_of_any_false bs r h.2

theorem getD_replicate_false (n r : Nat) : (List.replicate n false).getD r false = false := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    cases r with
    | zero => simp [List.replicate_succ]
    | succ r => simpa [List.replicate_succ] using ih r

theorem getD_map_valid : ∀ (y : List JF) (r : Nat),
    (y.map JF.valid).getD r false = (y.getD r .nan).valid
  | [], r => by simp [JF.valid]
  | a :: as, 0 => by simp
  | a :: as, r + 1 => by simpa using getD_map_valid as r

theorem mapM_ok {α β : Type} (f : α → Jl β) (d : α) (e : β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = .ok ys →
      ys.length = xs.length ∧ ∀ r, r < xs.length → f (xs.getD r d) = .ok (ys.getD r e)
  | [], ys, h => by
    simp [List.mapM_nil, pure, Except.pure] at h
    subst h; simp
  | a :: as, ys, h => by
    rw [List.mapM_cons] at h
    cases hfa : f a with
    | error err => simp [hfa, bind, Except.bind] at h
    | ok b =>
      cases hm : as.mapM f with
      | error err => simp [hfa, hm, bind, Except.bind] at h
      | ok bs =>
        simp [hfa, hm, bind, Except.bind, pure, Except.pure] at h
        subst h
        obtain ⟨hl, hr⟩ := mapM_ok f d e as bs hm
        refine ⟨by simp [hl], fun r hr' => ?_⟩
        cases r with
        | zero => simpa using hfa
        | succ r => simpa using hr r (by simp at hr'; omega)

private theorem degnInvertGo_spec (L : Lib) (op : Op) (I : Nat) (sibs : List (Option (List JF))) :
    ∀ (ys : List JF) (r : Nat) (done out : List JF) (b : Bool),
      degnInvertGo L op I sibs r done ys = .ok (b, out) →
      out.length = done.length + ys.length ∧
      (b = true → (∀ k, k < done.length → out.getD k .nan = done.getD k .nan) ∧
        ∀ k, k < ys.length → ∃ g,
          approxInv L (route op I (invArgs sibs (r + k) (ys.getD k .nan))) = some g ∧
          g (ys.getD k .nan) = .ok (out.getD (done.length + k) .nan)) ∧
      (b = false → ∃ k, k < ys.length ∧
        approxInv L (route op I (invArgs sibs (r + k) (ys.getD k .nan))) = none)
  | [], r, done, out, b, h => by
    simp only [degnInvertGo, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | yr :: rest, r, done, out, b, h => by
    simp only [degnInvertGo] at h
    cases ha : approxInv L (route op I (invArgs sibs r yr)) with
    | none =>
      simp only [ha, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by simp, by simp, fun _ => ⟨0, by simp, by simpa using ha⟩⟩
    | some g =>
      simp only [ha] at h
      cases hg : g yr with
      | error err => simp [hg, bind, Except.bind] at h
      | ok v =>
        simp only [hg, bind, Except.bind] at h
        obtain ⟨hl, ht, hf⟩ := degnInvertGo_spec L op I sibs rest (r + 1) (done ++ [v]) out b h
        refine ⟨by simp at hl ⊢; omega, fun hb => ?_, fun hb => ?_⟩
        · obtain ⟨hpre, hrows⟩ := ht hb
          refine ⟨fun k hk => ?_, fun k hk => ?_⟩
          · rw [hpre k (by simp; omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
          · cases k with
            | zero =>
              refine ⟨g, by simpa using ha, ?_⟩
              have := hpre done.length (by simp)
              simp only [List.getD_cons_zero, Nat.add_zero]
              rw [this]
              simpa [List.getD_eq_getElem?_getD] using hg
            | succ k =>
              obtain ⟨g', hg', hk'⟩ := hrows k (by simp at hk; omega)
              refine ⟨g', ?_, ?_⟩
              · have e : r + 1 + k = r + (k + 1) := by omega
                rw [e] at hg'
                simpa using hg'
              · have e : (done ++ [v]).length + k = done.length + (k + 1) := by simp; omega
                rw [e] at hk'
                simpa using hk'
        · obtain ⟨k, hk, hn⟩ := hf hb
          refine ⟨k + 1, by simp; omega, ?_⟩
          have e : r + 1 + k = r + (k + 1) := by omega
          rw [e] at hn
          simpa using hn

private theorem degnInvert_spec (L : Lib) (op : Op) (I : Nat) (sibs : List (Option (List JF)))
    (y out : List JF) (b : Bool) (h : degnInvert L op I sibs y = .ok (b, out)) :
    out.length = y.length ∧
    (b = true → ∀ r, r < y.length → ∃ g,
      approxInv L (route op I (invArgs sibs r (y.getD r .nan))) = some g ∧
      g (y.getD r .nan) = .ok (out.getD r .nan)) ∧
    (b = false → ∃ k, k < y.length ∧
      approxInv L (route op I (invArgs sibs k (y.getD k .nan))) = none) := by
  obtain ⟨hl, ht, hf⟩ := degnInvertGo_spec L op I sibs y 0 [] out b h
  refine ⟨by simpa using hl, fun hb r hr => ?_, fun hb => ?_⟩
  · obtain ⟨_, hrows⟩ := ht hb
    obtain ⟨g, hg, hv⟩ := hrows r hr
    exact ⟨g, by simpa using hg, by simpa using hv⟩
  · obtain ⟨k, hk, hn⟩ := hf hb
    exact ⟨k, hk, by simpa using hn⟩

private theorem evalSiblings_rows (L : Lib) (ops : Ops) (X : List Row) :
    ∀ (cs : List (Tree JF)) (i : Nat) (out : Option (List (Option (List JF)))),
      evalSiblings (evalSibling L ops X) cs i = .ok out →
      ∃ sibs, out = some sibs ∧
        (∀ col, some col ∈ sibs → col.length = X.length) ∧
        ∀ r, r < X.length →
          evalSiblings (evalSiblingRow L ops (X.getD r [])) cs i = .ok (some (siblingRow sibs r))
  | [], i, out, h => by
    cases h
    exact ⟨[], rfl, by simp, fun _ _ => rfl⟩
  | c :: cs, i, out, h => by
    by_cases hi : i = 1
    · subst i
      cases ht : evalSiblings (evalSibling L ops X) cs 0 with
      | error e => simp [evalSiblings, ht, bind, Except.bind] at h
      | ok os =>
        obtain ⟨sibs, rfl, hlen, hrow⟩ := evalSiblings_rows L ops X cs 0 os ht
        simp [evalSiblings, ht, bind, Except.bind, pure, Except.pure] at h
        subst out
        refine ⟨none :: sibs, rfl, by simpa using hlen, fun r hr => ?_⟩
        simp only [evalSiblings, hrow r hr, bind, Except.bind, pure, Except.pure]
        rfl
    · cases hc : evalArr L ops X c with
      | error e => simp [evalSiblings, hi, evalSibling, hc, Except.map, bind, Except.bind] at h
      | ok col =>
        cases ht : evalSiblings (evalSibling L ops X) cs (i - 1) with
        | error e =>
          simp [evalSiblings, hi, evalSibling, hc, ht, Except.map, bind, Except.bind] at h
        | ok os =>
          obtain ⟨sibs, rfl, hlen, hrow⟩ := evalSiblings_rows L ops X cs (i - 1) os ht
          simp [evalSiblings, hi, evalSibling, hc, ht, Except.map, bind, Except.bind, pure, Except.pure] at h
          subst out
          obtain ⟨hcol, hcRow⟩ := mapM_ok _ [] .nan X col (evalArr_ok hc)
          refine ⟨some col :: sibs, rfl, ?_, fun r hr => ?_⟩
          · intro xs hs
            rcases List.mem_cons.mp hs with he | hm
            · cases he; exact hcol
            · exact hlen xs hm
          · simp only [evalSiblings, if_neg hi, evalSiblingRow, hcRow r hr, hrow r hr,
              Except.map, bind, Except.bind, pure, Except.pure]
            rfl

private theorem siblingMask_spec (X : List Row) (sibs : List (Option (List JF)))
    (hcols : ∀ col, some col ∈ sibs → col.length = X.length) (valid : List Bool)
    (hv : valid.length = X.length) :
    (siblingMask valid sibs).length = X.length ∧ ∀ r,
      (siblingMask valid sibs).getD r false =
        (valid.getD r false && (siblingRow sibs r).all (Option.all JF.valid)) := by
  induction sibs generalizing valid with
  | nil => exact ⟨hv, by simp [siblingMask, siblingRow]⟩
  | cons s ss ih =>
    have ht (col) (hc : some col ∈ ss) := hcols col (List.mem_cons_of_mem _ hc)
    cases s with
    | none =>
      simpa [siblingMask, siblingRow, Option.all] using ih ht valid hv
    | some col =>
      have hcol := hv.trans (hcols col (by simp)).symm
      obtain ⟨h1, h2⟩ := ih ht (andMask valid col) ((andMask_length _ _ hcol).trans hv)
      refine ⟨h1, fun r => ?_⟩
      change (siblingMask (andMask valid col) ss).getD r false = _
      rw [h2, andMask_getD _ _ r hcol]
      simp [siblingRow, Option.all, Bool.and_assoc]

private theorem spec_false {X : List Row} {stable : Prop} {R : Row → JF → Jl (Option JF)}
    {y : List JF} {valid : List Bool} {vals : List JF} {mask : List Bool}
    (hl : vals.length = X.length) (hm : mask.length = X.length)
    (hf : ∀ r, mask.getD r false = false)
    (hn : ∀ r, r < X.length → stable → valid.getD r false = true → ∀ v,
      R (X.getD r []) (y.getD r .nan) ≠ .ok (some v)) :
    Spec X stable R y valid vals mask := by
  refine ⟨hl, hm, fun r hr => ?_⟩
  rw [hf]
  refine ⟨by simp, ?_⟩
  rintro hs hv ⟨v, h⟩
  exact (hn r hr hs hv v h).elim

private theorem arrayCase_spec (L : Lib) (ops : Ops) (op : Op) (cs : List (Tree JF)) (i : Nat)
    (X : List Row) (y : List JF) (valid : List Bool) (vals : List JF) (mask : List Bool)
    (k : List JF → List Bool → Jl (List JF × List Bool)) (kr R : Row → JF → Jl (Option JF))
    (hR : ∀ row yv, R row yv = rowCase L ops op cs i row yv (kr row))
    (hop : StableInverseOps L ops → StableInverseAvailability L op)
    (hy : y.length = X.length) (hv : valid.length = X.length)
    (hk : ∀ y1 v1 vals mask, y1.length = X.length → v1.length = X.length →
      k y1 v1 = .ok (vals, mask) → Spec X (StableInverseOps L ops) kr y1 v1 vals mask)
    (h : arrayCase L (evalSibling L ops X) op cs i y valid k = .ok (vals, mask)) :
    Spec X (StableInverseOps L ops) R y valid vals mask := by
  cases hs : evalSiblings (evalSibling L ops X) cs i with
  | error e => simp [arrayCase, hs, bind, Except.bind] at h
  | ok out =>
    obtain ⟨sibs, rfl, hcols, hsrow⟩ := evalSiblings_rows L ops X cs i out hs
    obtain ⟨hlen, hbits⟩ := siblingMask_spec X sibs hcols valid hv
    have hrow r (hr : r < X.length) :
        R (X.getD r []) (y.getD r .nan) =
          rowStep L op i (siblingRow sibs r) (y.getD r .nan) (kr (X.getD r [])) := by
      simp only [hR, rowCase, hsrow r hr, bind, Except.bind]
    simp only [arrayCase, hs, bind, Except.bind] at h
    split at h
    · rename_i hstop
      cases h
      refine spec_false hy hlen (fun r => getD_of_any_false _ r hstop.2) (fun r hr _ hvr v => ?_)
      have hb := getD_of_any_false _ r hstop.2
      rw [hbits, hvr, Bool.true_and] at hb
      rw [hrow r hr]
      simp [rowStep, hb, pure, Except.pure]
    · cases hi : degnInvert L op i sibs y with
      | error e => rw [hi] at h; cases h
      | ok p =>
        obtain ⟨complete, ys⟩ := p
        rw [hi] at h
        obtain ⟨hl, hok, hno⟩ := degnInvert_spec L op i sibs y ys complete hi
        have hl : ys.length = X.length := hl.trans hy
        cases complete with
        | false =>
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          refine spec_false hl (by simp [hy]) (getD_replicate_false _) (fun r hr hstable _ v => ?_)
          obtain ⟨j, _, hnone⟩ := hno rfl
          have hall (args : List JF) : approxInv L (route op i args) = none := by
            have hb := hop hstable i (invArgs sibs j (y.getD j .nan)) args
            rw [hnone] at hb
            cases ha : approxInv L (route op i args) <;> simp_all
          rw [hrow r hr]
          cases hb : (siblingRow sibs r).all (Option.all JF.valid) <;>
            simp [rowStep, hb, hall, pure, Except.pure]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          let mk := andMask (siblingMask valid sibs) ys
          have hmk : mk.length = X.length := (andMask_length _ _ (hlen.trans hl.symm)).trans hlen
          have hmkRow r : mk.getD r false = (valid.getD r false &&
              ((siblingRow sibs r).all (Option.all JF.valid) && (ys.getD r .nan).valid)) := by
            rw [andMask_getD _ _ r (hlen.trans hl.symm), hbits, Bool.and_assoc]
          let pass r := (siblingRow sibs r).all (Option.all JF.valid) && (ys.getD r .nan).valid
          have hstep r (hr : r < X.length) :
              R (X.getD r []) (y.getD r .nan) =
                if pass r then kr (X.getD r []) (ys.getD r .nan) else .ok none := by
            obtain ⟨g, hg, hgval⟩ := hok rfl r (hy ▸ hr)
            rw [hrow r hr]
            unfold rowStep
            unfold invArgs at hg
            cases hb : (siblingRow sibs r).all (Option.all JF.valid) <;>
              simp only [pass, hb, hg, hgval, Bool.false_and, Bool.true_and, Bool.not_true,
                Bool.not_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
          change (if mk.any id then k ys mk else pure (ys, mk)) = .ok (vals, mask) at h
          split at h
          · obtain ⟨ho, hm, hh⟩ := hk ys mk vals mask hl hmk h
            refine ⟨ho, hm, fun r hr => ?_⟩
            obtain ⟨hforward, hback⟩ := hh r hr
            have hb : mk.getD r false = (valid.getD r false && pass r) := hmkRow r
            rw [hstep r hr]
            constructor
            · intro hmv
              obtain ⟨hbit, he⟩ := hforward hmv
              rw [hb, Bool.and_eq_true] at hbit
              obtain ⟨hvr, hp⟩ := hbit
              exact ⟨hvr, by rwa [if_pos hp]⟩
            · intro hstable hvr
              rintro ⟨v, he⟩
              by_cases hp : pass r = true
              · exact hback hstable (by rw [hb, hvr, hp]; rfl) ⟨v, by rwa [if_pos hp] at he⟩
              · rw [if_neg hp] at he
                cases he
          · rename_i hstop
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨he, he'⟩ := h
            subst vals
            subst mask
            have hf r := getD_of_any_false mk r (Bool.eq_false_iff.mpr hstop)
            refine spec_false hl hmk hf (fun r hr _ hvr v => ?_)
            have hz := hf r
            rw [hmkRow, hvr, Bool.true_and] at hz
            change pass r = false at hz
            rw [hstep r hr]
            simp [hz]

private theorem invM_spec (L : Lib) (ops : Ops) (X : List Row) :
    ∀ (t : Tree JF) (loc : Option (List Nat)) (y : List JF) (valid : List Bool)
      (vals : List JF) (mask : List Bool),
      y.length = X.length → valid.length = X.length →
      invM L ops X t loc y valid = .ok (vals, mask) →
      Spec X (StableInverseOps L ops) (rowInv L ops t loc) y valid vals mask := by
  intro t
  induction t using Tree.induction with
  | hc v =>
    intro loc y valid vals mask hy hv h
    rw [invM.eq_def] at h
    by_cases hf : loc = some []
    · rw [if_pos hf] at h
      cases h
      refine ⟨hy, hv, fun r _ => ?_⟩
      rw [rowInv.eq_def, if_pos hf]
      simp [pure, Except.pure]
    · rw [if_neg hf] at h
      cases h
      exact spec_false hy (by simp [hy]) (getD_replicate_false _)
        (fun _ _ _ _ _ => by rw [rowInv.eq_def, if_neg hf]; simp [pure, Except.pure])
  | hf f =>
    intro loc y valid vals mask hy hv h
    rw [invM.eq_def] at h
    by_cases ht : loc = some []
    · rw [if_pos ht] at h
      cases h
      refine ⟨hy, hv, fun r _ => ?_⟩
      rw [rowInv.eq_def, if_pos ht]
      simp [pure, Except.pure]
    · rw [if_neg ht] at h
      cases h
      exact spec_false hy (by simp [hy]) (getD_replicate_false _)
        (fun _ _ _ _ _ => by rw [rowInv.eq_def, if_neg ht]; simp [pure, Except.pure])
  | hb o cs ih =>
    intro loc y valid vals mask hy hv h
    rw [invM.eq_def] at h
    by_cases hf : loc = some []
    · rw [if_pos hf] at h
      cases h
      refine ⟨hy, hv, fun r _ => ?_⟩
      rw [rowInv.eq_def, if_pos hf]
      simp [pure, Except.pure]
    · rw [if_neg hf] at h
      dsimp only at h
      let i := childSlot loc cs.length
      change (match hchild : cs[i - 1]? with
        | none => pure (y, List.replicate y.length false)
        | some c => opDispatch ops cs.length o >>= fun op =>
          arrayCase L (evalSibling L ops X) op cs i y valid (invM L ops X c (subLoc loc i))) = _ at h
      split at h
      · rename_i hc
        cases h
        refine spec_false hy (by simp [hy]) (getD_replicate_false _) (fun _ _ _ _ _ => ?_)
        rw [rowInv.eq_def, if_neg hf]
        dsimp only
        split
        · simp [pure, Except.pure]
        · rename_i c hc'
          rw [hc] at hc'
          cases hc'
      · rename_i c hc
        cases ho : opDispatch ops cs.length o with
        | error e => simp only [ho, bind, Except.bind] at h; cases h
        | ok op =>
          simp only [ho, bind, Except.bind] at h
          refine arrayCase_spec L ops op cs i X y valid vals mask _ _ _ (fun row yv => ?_)
            (fun hs => hs _ _ _ (List.length_pos_of_mem (List.mem_of_getElem? hc)) ho) hy hv
            (ih c (List.mem_of_getElem? hc) (subLoc loc i)) h
          rw [rowInv.eq_def, if_neg hf]
          dsimp only
          split
          · rename_i hc'
            rw [hc] at hc'
            cases hc'
          · rename_i c' hc'
            rw [hc] at hc'
            cases hc'
            simp only [ho, bind, Except.bind, i]

/-! ## Properties -/

/-- Even value-dependent inverse lookup cannot produce a false positive on normal return. -/
def maskedRowSound : Prop :=
  ∀ (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (loc : Option (List Nat))
    (y vals : List JF) (mask : List Bool),
    y.length = X.length → evalInverseMasked L ops X t loc y = .ok (vals, mask) →
    vals.length = X.length ∧ mask.length = X.length ∧
    ∀ r, r < X.length → mask.getD r false = true →
      rowSpec L ops t loc (X.getD r []) (y.getD r .nan) = .ok (some (vals.getD r .nan))

theorem maskedRowSound_holds : maskedRowSound := by
  intro L ops X t loc y vals mask hy h
  have hv : (y.map JF.valid).length = X.length := by simp [hy]
  obtain ⟨h1, h2, h3⟩ := invM_spec L ops X t loc y (y.map JF.valid) vals mask hy hv h
  refine ⟨h1, h2, fun r hr hm => ?_⟩
  obtain ⟨hvalid, hgot⟩ := (h3 r hr).1 hm
  rw [getD_map_valid] at hvalid
  rwa [rowSpec, if_pos hvalid]

/-- With stable inverse availability, `eval_inverse_tree_array_masked` agrees with the
per-row inversion: row `r` is marked
valid exactly when `y[r]`, every inverse step from the root to the node, and every sibling
value on that path are finite at row `r` (with the path's operators all invertible), and the
returned value at a valid row is the inverted value. `eval_inverse_tree_array` and
`_eval_inverse_tree_array` return the same values with `all(valid)`
(`src/EvaluateInverse.jl:80-183`). -/
def maskedRowSpec : Prop :=
  ∀ (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (loc : Option (List Nat))
    (y vals : List JF) (mask : List Bool),
    StableInverseOps L ops → y.length = X.length →
    evalInverseMasked L ops X t loc y = .ok (vals, mask) →
    vals.length = X.length ∧ mask.length = X.length ∧
    (∀ r, r < X.length →
      (mask.getD r false = true ↔
        ∃ v, rowSpec L ops t loc (X.getD r []) (y.getD r .nan) = .ok (some v)) ∧
      (mask.getD r false = true →
        rowSpec L ops t loc (X.getD r []) (y.getD r .nan) = .ok (some (vals.getD r .nan)))) ∧
    evalInverse L ops X t loc y = .ok (vals, mask.all id)

theorem maskedRowSpec_holds : maskedRowSpec := by
  intro L ops X t loc y vals mask hs hy h
  obtain ⟨h1, h2, hsound⟩ := maskedRowSound_holds L ops X t loc y vals mask hy h
  have hv : (y.map JF.valid).length = X.length := by simp [hy]
  obtain ⟨_, _, h3⟩ := invM_spec L ops X t loc y (y.map JF.valid) vals mask hy hv h
  refine ⟨h1, h2, fun r hr => ⟨⟨fun hm => ⟨_, hsound r hr hm⟩, ?_⟩, hsound r hr⟩, ?_⟩
  · rintro ⟨v, he⟩
    unfold rowSpec at he
    by_cases hval : (y.getD r .nan).valid = true
    · rw [if_pos hval] at he
      exact (h3 r hr).2 hs ((getD_map_valid y r).trans hval) ⟨v, he⟩
    · rw [if_neg hval] at he
      cases he
  · unfold evalInverse
    rw [h]
    rfl

example : evalInverseMasked nanLib [] [[.fin 1]] (.feature 1) (some []) [.fin 2] =
    .ok ([.fin 2], [true]) := by with_unfolding_all rfl

/-- The lack of an inverse at a visited slot, independent of the fixed argument values. -/
def NoInvOnPath (L : Lib) (ops : Ops) : Tree JF → List Nat → Prop
  | .branch o cs, i :: rest =>
    (∃ op, opDispatch ops cs.length o = .ok op ∧
      ∀ a, approxInv L (route op (childSlot (some (i :: rest)) cs.length) a) = none) ∨
    (1 ≤ i ∧ ∃ c, cs[i - 1]? = some c ∧ NoInvOnPath L ops c rest)
  | _, _ => False
termination_by _ p => p.length

private theorem rowCase_ok {L : Lib} {ops : Ops} {op : Op} {cs : List (Tree JF)} {i : Nat}
    {row : Row} {y v : JF} {k : JF → Jl (Option JF)}
    (h : rowCase L ops op cs i row y k = .ok (some v)) :
    ∃ sibs g w, evalSiblings (evalSiblingRow L ops row) cs i = .ok (some sibs) ∧
      sibs.all (Option.all JF.valid) = true ∧
      approxInv L (route op i (sibs.map (·.getD y))) = some g ∧
      g y = .ok w ∧ w.valid = true ∧ k w = .ok (some v) := by
  cases hs : evalSiblings (evalSiblingRow L ops row) cs i with
  | error e => simp [rowCase, hs, bind, Except.bind] at h
  | ok ss =>
    cases ss with
    | none => simp [rowCase, hs, bind, Except.bind, pure, Except.pure] at h
    | some sibs =>
      simp only [rowCase, hs, bind, Except.bind, rowStep] at h
      cases hv : sibs.all (Option.all JF.valid) with
      | false => simp [hv, pure, Except.pure] at h
      | true =>
        simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hg : approxInv L (route op i (sibs.map (·.getD y))) with
        | none => simp [hg, pure, Except.pure] at h
        | some g =>
          cases hw : g y with
          | error e => simp [hg, hw] at h
          | ok w =>
            cases hz : w.valid with
            | false => simp [hg, hw, hz, pure, Except.pure] at h
            | true =>
              refine ⟨sibs, g, w, rfl, hv, hg, hw, hz, ?_⟩
              simpa only [hg, hw, hz, bind, Except.bind, ↓reduceIte] using h

private theorem rowInv_branch_ok {L : Lib} {ops : Ops} {o : Nat} {cs : List (Tree JF)}
    {loc : Option (List Nat)} {row : Row} {y v : JF} (hn : loc ≠ some [])
    (h : rowInv L ops (.branch o cs) loc row y = .ok (some v)) :
    let i := childSlot loc cs.length
    ∃ c op sibs g w, cs[i - 1]? = some c ∧ opDispatch ops cs.length o = .ok op ∧
      evalSiblings (evalSiblingRow L ops row) cs i = .ok (some sibs) ∧
      sibs.all (Option.all JF.valid) = true ∧
      approxInv L (route op i (sibs.map (·.getD y))) = some g ∧
      g y = .ok w ∧ w.valid = true ∧ rowInv L ops c (subLoc loc i) row w = .ok (some v) := by
  rw [rowInv.eq_def, if_neg hn] at h
  dsimp only at h ⊢
  split at h
  · simp [pure, Except.pure] at h
  · rename_i c hc
    cases ho : opDispatch ops cs.length o with
    | error e => simp only [ho, bind, Except.bind] at h; cases h
    | ok op =>
      simp only [ho, bind, Except.bind] at h
      obtain ⟨sibs, g, w, he, hv, hg, hw, hx, hk⟩ := rowCase_ok h
      exact ⟨c, op, sibs, g, w, hc, rfl, he, hv, hg, hw, hx, hk⟩

private theorem rowInv_absent (L : Lib) (ops : Ops) (row : Row) (t : Tree JF) (y v : JF) :
    rowInv L ops t none row y ≠ .ok (some v) := by
  induction t using Tree.induction generalizing y with
  | hc a => simp [rowInv, pure, Except.pure]
  | hf f => simp [rowInv, pure, Except.pure]
  | hb o cs ih =>
    intro h
    obtain ⟨c, _, _, _, w, hc, _, _, _, _, _, _, hk⟩ := rowInv_branch_ok (by simp) h
    exact ih c (List.mem_of_getElem? hc) w hk

private theorem childSlot_range (loc : Option (List Nat)) (d : Nat) (hd : 0 < d) :
    1 ≤ childSlot loc d ∧ childSlot loc d ≤ d := by
  cases loc with
  | none => exact ⟨hd, Nat.le_refl _⟩
  | some p =>
    cases p with
    | nil => exact ⟨hd, Nat.le_refl _⟩
    | cons i p =>
      simp only [childSlot]
      by_cases h : 1 ≤ i ∧ i < d
      · rw [if_pos h]; omega
      · rw [if_neg h]; exact ⟨hd, Nat.le_refl _⟩

private theorem rowInv_at_slot {L : Lib} {ops : Ops} {o : Nat} {cs : List (Tree JF)}
    {i : Nat} {p : List Nat} {row : Row} {y v : JF}
    (h : rowInv L ops (.branch o cs) (some (i :: p)) row y = .ok (some v)) :
    ∃ c op sibs g w, 1 ≤ i ∧ i ≤ cs.length ∧ cs[i - 1]? = some c ∧
      opDispatch ops cs.length o = .ok op ∧
      evalSiblings (evalSiblingRow L ops row) cs i = .ok (some sibs) ∧
      sibs.all (Option.all JF.valid) = true ∧
      approxInv L (route op i (sibs.map (·.getD y))) = some g ∧
      g y = .ok w ∧ w.valid = true ∧ rowInv L ops c (some p) row w = .ok (some v) := by
  obtain ⟨c, op, sibs, g, w, hc, ho, hs, hv, hg, hw, hz, hk⟩ := rowInv_branch_ok (by simp) h
  have hi : i = childSlot (some (i :: p)) cs.length := by
    by_cases he : i = childSlot (some (i :: p)) cs.length
    · exact he
    · simp only [subLoc, if_neg he] at hk
      exact (rowInv_absent L ops row c w v hk).elim
  have hd : 0 < cs.length := List.length_pos_of_mem (List.mem_of_getElem? hc)
  obtain ⟨h1, h2⟩ := childSlot_range (some (i :: p)) cs.length hd
  rw [← hi] at h1 h2 hc hs hg hk
  simp only [subLoc] at hk
  exact ⟨c, op, sibs, g, w, h1, h2, hc, ho, hs, hv, hg, hw, hz, hk⟩

private theorem rowInv_noinv (L : Lib) (ops : Ops) (row : Row) (t : Tree JF)
    (p : List Nat) (y v : JF) (hn : NoInvOnPath L ops t p) :
    rowInv L ops t (some p) row y ≠ .ok (some v) := by
  induction t using Tree.induction generalizing p y with
  | hc a => simp [NoInvOnPath] at hn
  | hf f => simp [NoInvOnPath] at hn
  | hb o cs ih =>
    cases p with
    | nil => simp [NoInvOnPath] at hn
    | cons i p =>
      intro h
      obtain ⟨c, op, ss, g, w, h1, hd, hc, ho, _, _, hg, _, _, hk⟩ := rowInv_at_slot h
      rw [NoInvOnPath.eq_def] at hn
      rcases hn with ⟨op', ho', hno⟩ | ⟨_, c', hc', hn'⟩
      · rw [ho] at ho'
        cases ho'
        have he : childSlot (some (i :: p)) cs.length = i := by
          simp only [childSlot]
          split <;> omega
        have hn := hno (ss.map (·.getD y))
        rw [he, hg] at hn
        cases hn
      · rw [hc] at hc'
        cases hc'
        exact ih c (List.mem_of_getElem? hc) p w hn' hk

private theorem incompleteSibling_holds (L : Lib) (op : Op)
    (ev : Tree JF → Jl (Option (List JF))) (cs : List (Tree JF)) (i : Nat)
    (y : List JF) (valid : List Bool) (k : List JF → List Bool → Jl (List JF × List Bool))
    (h : evalSiblings ev cs i = .ok none) :
    arrayCase L ev op cs i y valid k = .ok (y, List.replicate y.length false) := by
  simp [arrayCase, h, bind, Except.bind, pure, Except.pure]

example :
    let ev : Tree JF → Jl (Option (List JF)) := fun
      | .feature 2 => .ok none
      | _ => .error .boundsError
    arrayCase nanLib ev (.t .fma) [.feature 1, .feature 2, .feature 3] 1 [.fin 17] [true]
      (fun _ _ => .error .boundsError) = .ok ([.fin 17], [false]) := by
  apply incompleteSibling_holds
  rfl

/-- A structural failure yields an all-false mask: when the node is not in the tree, or an
operator on the path to it has no `approx_inverse` at that position (e.g. `abs`, `relu`,
`mod`, a user operator without an InverseFunctions.jl inverse), every row is invalid
(`src/EvaluateInverse.jl:113-114`). -/
def structuralFailure : Prop :=
  ∀ (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (loc : Option (List Nat))
    (y vals : List JF) (mask : List Bool),
    y.length = X.length → evalInverseMasked L ops X t loc y = .ok (vals, mask) →
    (loc = none ∨ ∃ p, loc = some p ∧ NoInvOnPath L ops t p) →
    ∀ r, mask.getD r false = false

theorem structuralFailure_holds : structuralFailure := by
  intro L ops X t loc y vals mask hy h hs r
  obtain ⟨_, h2, h3⟩ := maskedRowSound_holds L ops X t loc y vals mask hy h
  by_cases hr : r < X.length
  · cases hm : mask.getD r false with
    | false => rfl
    | true =>
      let v := vals.getD r .nan
      have hv := h3 r hr hm
      unfold rowSpec at hv
      by_cases hyv : (y.getD r .nan).valid = true
      · rw [if_pos hyv] at hv
        rcases hs with rfl | ⟨p, rfl, hn⟩
        · exact absurd hv (rowInv_absent L ops _ t _ v)
        · exact absurd hv (rowInv_noinv L ops _ t p _ v hn)
      · rw [if_neg hyv] at hv; cases hv
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mask.length ≤ r)]

example : evalInverseMasked nanLib [] [[.fin 1]] (.feature 1) none [.fin 2] =
    .ok ([.fin 2], [false]) := by with_unfolding_all rfl

/-! ## Rewriting the node reproduces the target -/

/-- Replace the subtree at the one-based path `p`. -/
def replacePath : Tree JF → List Nat → Tree JF → Tree JF
  | _, [], u => u
  | .branch o cs, i :: rest, u =>
    if 1 ≤ i then
      match cs[i - 1]? with
      | some c => .branch o (cs.set (i - 1) (replacePath c rest u))
      | none => .branch o cs
    else .branch o cs
  | t, _ :: _, _ => t
termination_by _ p _ => p.length

/-- Every enum operator, inverted at any position with finite arguments, is a right inverse
wherever it returns a finite value. -/
def RightInvOps (L : Lib) (ops : Ops) : Prop :=
  ∀ (d o : Nat) (op : Op) (I : Nat) (args : List JF) (g : JF → Jl JF) (v : JF),
    opDispatch ops d o = .ok op → args.length = d → 1 ≤ I → I ≤ d →
    (∀ a ∈ args, a.valid = true) → approxInv L (route op I args) = some g →
    g (args.getD (I - 1) .nan) = .ok v → v.valid = true →
    op.eval L (args.set (I - 1) v) = .ok (args.getD (I - 1) .nan)

theorem opDispatch_lookup (ops : Ops) (d o : Nat) (op : Op) (h : opDispatch ops d o = .ok op)
    (h1 : 1 ≤ o) (h2 : o ≤ nopsOf ops d) : (ops[d - 1]?.getD [])[o - 1]? = some op := by
  unfold opDispatch at h
  unfold nopsOf at h2
  have hne : ¬ (ops[d - 1]?.getD []).length = 0 := by omega
  rw [if_neg hne] at h
  have hidx : (if 1 ≤ o ∧ o < (ops[d - 1]?.getD []).length then o
      else (ops[d - 1]?.getD []).length) = o := by
    split <;> omega
  rw [hidx] at h
  revert h
  cases hx : (ops[d - 1]?.getD [])[o - 1]? with
  | none => intro h; cases h
  | some op' => intro h; cases h; rfl

theorem evalRow_branch (L : Lib) (ops : Ops) (row : Row) (o : Nat) (cs : List (Tree JF))
    (vs : List JF) (op : Op) (hvs : evalRows L ops row cs = .ok vs)
    (hlk : (ops[cs.length - 1]?.getD [])[o - 1]? = some op) :
    evalRow L ops row (.branch o cs) = op.eval L vs := by
  simp only [evalRow, hvs, hlk, bind, Except.bind]

private def putSlot {α : Type} (i : Nat) (xs : List α) (x : α) : List α :=
  if i = 0 then xs else xs.set (i - 1) x

private theorem putSlot_cons {α : Type} (i : Nat) (xi x : α) (xs : List α) (h : i ≠ 1) :
    putSlot i (xi :: xs) x = xi :: putSlot (i - 1) xs x := by
  obtain _ | _ | i := i
  · rfl
  · exact (h rfl).elim
  · simp [putSlot]

/-- Filling the hole evaluates to the sibling values with exactly slot `i` replaced. -/
private theorem evalSiblings_replace (L : Lib) (ops : Ops) (row : Row) (y : JF) :
    ∀ (cs : List (Tree JF)) (i : Nat) (sibs : List (Option JF)),
      evalSiblings (evalSiblingRow L ops row) cs i = .ok (some sibs) →
      sibs.length = cs.length ∧
      (1 ≤ i → i ≤ cs.length → sibs[i - 1]? = some none) ∧
      ∀ u w, evalRow L ops row u = .ok w →
        evalRows L ops row (putSlot i cs u) = .ok (putSlot i (sibs.map (·.getD y)) w)
  | [], _, _, h => by
    cases h
    simp [putSlot, evalRows, pure, Except.pure] <;> omega
  | c :: cs, i, sibs, h => by
    by_cases hi : i = 1
    · subst i
      cases hr : evalSiblings (evalSiblingRow L ops row) cs 0 with
      | error e => simp [evalSiblings, hr, bind, Except.bind] at h
      | ok ss =>
        cases ss with
        | none => simp [evalSiblings, hr, bind, Except.bind, pure, Except.pure] at h
        | some ss =>
          simp [evalSiblings, hr, bind, Except.bind, pure, Except.pure] at h
          subst sibs
          obtain ⟨hl, _, hrows⟩ := evalSiblings_replace L ops row y cs 0 ss hr
          refine ⟨by simp [hl], by simp, fun u w hu => ?_⟩
          have htail := hrows u w hu
          simp [putSlot] at htail
          simp [putSlot, evalRows, hu, htail, bind, Except.bind, pure, Except.pure]
    · cases hc : evalRow L ops row c with
      | error e =>
        simp [evalSiblings, hi, evalSiblingRow, hc, Except.map, bind, Except.bind] at h
      | ok cv =>
        cases hr : evalSiblings (evalSiblingRow L ops row) cs (i - 1) with
        | error e =>
          simp [evalSiblings, hi, evalSiblingRow, hc, hr, Except.map, bind, Except.bind] at h
        | ok ss =>
          cases ss with
          | none =>
            simp [evalSiblings, hi, evalSiblingRow, hc, hr, Except.map,
              bind, Except.bind, pure, Except.pure] at h
          | some ss =>
            simp [evalSiblings, hi, evalSiblingRow, hc, hr, Except.map,
              bind, Except.bind, pure, Except.pure] at h
            subst sibs
            obtain ⟨hl, hz, hrows⟩ := evalSiblings_replace L ops row y cs (i - 1) ss hr
            refine ⟨by simp [hl], fun h1 hiLen => ?_, fun u w hu => ?_⟩
            · have hs : i - 1 = ((i - 1) - 1) + 1 := by omega
              rw [hs, List.getElem?_cons_succ]
              exact hz (by omega) (by simp at hiLen; omega)
            · rw [List.map_cons, putSlot_cons _ _ _ _ hi, putSlot_cons _ _ _ _ hi]
              simp [evalRows, hc, hrows u w hu, bind, Except.bind, pure, Except.pure]

private theorem fill_finite {sibs : List (Option JF)} {y : JF} (hy : y.valid = true)
    (hs : sibs.all (Option.all JF.valid) = true) :
    ∀ v ∈ sibs.map (·.getD y), v.valid = true := by
  intro v hm
  obtain ⟨s, hmem, rfl⟩ := List.mem_map.mp hm
  have hv := List.all_eq_true.mp hs s hmem
  cases s with
  | none => exact hy
  | some a => exact hv

theorem rowInv_reproduces (L : Lib) (ops : Ops) (row : Row) (hR : RightInvOps L ops)
    (D nf : Nat) :
    ∀ (t : Tree JF) (p : List Nat) (yv v : JF), t.WF D (nopsOf ops) nf → yv.valid = true →
      rowInv L ops t (some p) row yv = .ok (some v) →
      evalRow L ops row (replacePath t p (.const v)) = .ok yv := by
  intro t
  induction t using Tree.induction with
  | hc c =>
    intro p yv v _ _ h
    cases p with
    | nil => rw [rowInv.eq_def, if_pos rfl] at h; cases h; simp [replacePath, evalRow, pure, Except.pure]
    | cons i rest => rw [rowInv.eq_def, if_neg (by simp)] at h; cases h
  | hf f =>
    intro p yv v _ _ h
    cases p with
    | nil => rw [rowInv.eq_def, if_pos rfl] at h; cases h; simp [replacePath, evalRow, pure, Except.pure]
    | cons i rest => rw [rowInv.eq_def, if_neg (by simp)] at h; cases h
  | hb o cs ih =>
    intro p yv v hwf hyv h
    cases p with
    | nil => rw [rowInv.eq_def, if_pos rfl] at h; cases h; simp [replacePath, evalRow, pure, Except.pure]
    | cons i rest =>
      obtain ⟨c, op, sibs, g, w, h1, h2, hc, ho, hs, hvalid, hg, hw, hwv, hrec⟩ :=
        rowInv_at_slot h
      simp only [Tree.WF] at hwf
      obtain ⟨_, ⟨ho1, ho2, _⟩, hcs⟩ := hwf
      have hcm := List.mem_of_getElem? hc
      have hchild := ih c hcm rest w v (hcs c hcm) hwv hrec
      obtain ⟨hl, hole, hEval⟩ := evalSiblings_replace L ops row yv cs i sibs hs
      have hargs : (sibs.map (·.getD yv)).getD (i - 1) .nan = yv := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, hole h1 h2]
        rfl
      have hfor := hR cs.length o op i (sibs.map (·.getD yv)) g w ho
        (by simp [hl]) h1 h2 (fill_finite hyv hvalid) hg (by simpa only [hargs] using hw) hwv
      have heval := hEval _ _ hchild
      simp only [putSlot, if_neg (by omega : i ≠ 0)] at heval
      have hlook := opDispatch_lookup ops cs.length o op ho ho1 ho2
      rw [replacePath.eq_def]
      simp only [if_pos h1, hc]
      rw [evalRow_branch L ops row o _ _ op heval (by simpa only [List.length_set] using hlook), hfor, hargs]

/-- With operators that are right inverses wherever finite, every row the mask marks valid is
reproduced: evaluating the tree with the node replaced by that row's inverted value returns
the target `y[r]` (`src/EvaluateInverse.jl:68-79,102-120`). -/
def rightInverseReproduces : Prop :=
  ∀ (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (p : List Nat) (y vals : List JF)
    (mask : List Bool) (D nf r : Nat),
    RightInvOps L ops → t.WF D (nopsOf ops) nf → y.length = X.length →
    evalInverseMasked L ops X t (some p) y = .ok (vals, mask) → r < X.length →
    mask.getD r false = true →
    evalRow L ops (X.getD r []) (replacePath t p (.const (vals.getD r .nan))) = .ok (y.getD r .nan)

theorem rightInverseReproduces_holds : rightInverseReproduces := by
  intro L ops X t p y vals mask D nf r hR hwf hy h hr hm
  obtain ⟨_, _, hrows⟩ := maskedRowSound_holds L ops X t (some p) y vals mask hy h
  have hs := hrows r hr hm
  unfold rowSpec at hs
  by_cases hyv : (y.getD r .nan).valid = true
  · rw [if_pos hyv] at hs
    exact rowInv_reproduces L ops _ hR D nf t p _ _ hwf hyv hs
  · rw [if_neg hyv] at hs
    cases hs

theorem rightInvOps_empty (L : Lib) : RightInvOps L [] := by
  intro d o op I args g v h
  unfold opDispatch at h
  rw [if_pos (by simp)] at h
  cases h

example : RightInvOps nanLib [] ∧ (Tree.feature 1 : Tree JF).WF 2 (nopsOf []) 1 ∧
    evalInverseMasked nanLib [] [[.fin 1]] (.feature 1) (some []) [.fin 2] =
      .ok ([.fin 2], [true]) ∧ ([true] : List Bool).getD 0 false = true :=
  ⟨rightInvOps_empty nanLib, by simp [Tree.WF], by with_unfolding_all rfl, rfl⟩

/-- Operator enum for exact arithmetic, including a user-defined four-argument operator. -/
def exactOps : Ops := [[.u .neg, .u .inv], [.b .plus, .b .sub, .b .mult], [.t .fma], [quadOp]]

private theorem opDispatch_mem {ops : Ops} {d o : Nat} {op : Op}
    (h : opDispatch ops d o = .ok op) : op ∈ ops[d - 1]?.getD [] := by
  unfold opDispatch at h
  split at h
  · cases h
  · split at h
    · rename_i a ha
      cases h
      exact List.mem_of_getElem? ha
    · cases h

private theorem exactOps_operator (L : Lib) (d : Nat) (op : Op) (hd : 1 ≤ d)
    (hm : op ∈ exactOps[d - 1]?.getD []) :
    op.arity = d ∧ op.RightInverse L ∧ StableInverseAvailability L op := by
  obtain _ | _ | _ | _ | _ | d := d
  · omega
  · simp [exactOps] at hm
    rcases hm with rfl | rfl
    · exact ⟨rfl, neg_rightInverse L, builtinInverseAvailability L _ trivial⟩
    · exact ⟨rfl, inv_rightInverse L, builtinInverseAvailability L _ trivial⟩
  · simp [exactOps] at hm
    rcases hm with rfl | rfl | rfl
    · exact ⟨rfl, plus_rightInverse L, builtinInverseAvailability L _ trivial⟩
    · exact ⟨rfl, sub_rightInverse L, builtinInverseAvailability L _ trivial⟩
    · exact ⟨rfl, mult_rightInverse L, builtinInverseAvailability L _ trivial⟩
  · simp [exactOps] at hm
    subst op
    exact ⟨rfl, fma_rightInverse L, builtinInverseAvailability L _ trivial⟩
  · simp [exactOps] at hm
    subst op
    exact ⟨rfl, quadOp_rightInverse L, quadOp_stable L⟩
  · simp [exactOps] at hm

theorem rightInvOps_exactOps (L : Lib) : RightInvOps L exactOps := by
  intro d o op i args g v ho ha h1 h2 hfin hg hval hv
  obtain ⟨hd, hR, _⟩ := exactOps_operator L d op (by omega) (opDispatch_mem ho)
  exact hR i args g v (ha.trans hd.symm) h1 (hd ▸ h2) hfin hg hval hv

theorem exactOps_stable (L : Lib) : StableInverseOps L exactOps := by
  intro d o op hd ho
  exact (exactOps_operator L d op hd (opDispatch_mem ho)).2.2

/-- The concrete enum needs no operator hypothesis for exact reproduction. -/
def exactOpsReproduces : Prop :=
  ∀ (L : Lib) (X : List Row) (t : Tree JF) (p : List Nat) (y vals : List JF)
    (mask : List Bool) (D nf r : Nat),
    t.WF D (nopsOf exactOps) nf → y.length = X.length →
    evalInverseMasked L exactOps X t (some p) y = .ok (vals, mask) → r < X.length →
    mask.getD r false = true →
    evalRow L exactOps (X.getD r []) (replacePath t p (.const (vals.getD r .nan))) = .ok (y.getD r .nan)

theorem exactOpsReproduces_holds : exactOpsReproduces := by
  intro L X t p y vals mask D nf r
  exact rightInverseReproduces_holds L exactOps X t p y vals mask D nf r (rightInvOps_exactOps L)

private def fixtureRows : List Row :=
  [[.fin 2, .fin 3, .fin 5, .fin 7], [.fin 4, .fin 0, .fin 6, .fin 8],
   [.fin 0, .fin 4, .fin 7, .fin 9], [.fin 2, .fin 3, .nan, .fin 10]]

private def fixtureTree (d : Nat) : Tree JF :=
  .branch 1 ((List.range d).map fun i => .feature (i + 1))

private def fixtureResult (d i : Nat) : Jl (List (Option JF)) :=
  (evalInverseMasked nanLib exactOps fixtureRows (fixtureTree d) (some [i])
    [.fin 17, .fin 14, .fin 15, .fin 19]).map fun (vals, mask) =>
      List.zipWith (fun v valid => if valid then some v else none) vals mask

example : [1, 2, 3].map (fixtureResult 3) =
    [.ok [some (.fin 4), none, some (.fin 2), none],
     .ok [some (.fin 6), some (.fin 2), none, none],
     .ok [some (.fin 11), some (.fin 14), some (.fin 15), some (.fin 13)]] := by
  with_unfolding_all rfl

example : [1, 2, 3, 4].map (fixtureResult 4) =
    [.ok [some (.fin 8), some (.fin 0), some (.fin 3), none],
     .ok [some (.fin (-3)), some (.fin 4), some (.fin 1), none],
     .ok [some (.fin 11), some (.fin 2), some (.fin 10), some (.fin 10)],
     .ok [some (.fin 13), some (.fin 4), some (.fin 12), none]] := by
  with_unfolding_all rfl

/-- The second slot needs `-3` to reach `17`. Putting it in the third slot gives `3`. -/
theorem wrongSlot_counterexample :
    let row : Row := [.fin 2, .fin 3, .fin 5, .fin 7]
    evalInverseMasked nanLib exactOps [row] (fixtureTree 4) (some [2]) [.fin 17] =
      .ok ([.fin (-3)], [true]) ∧
    evalRow nanLib exactOps row (replacePath (fixtureTree 4) [3] (.const (.fin (-3)))) =
      .ok (.fin 3) := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- Ignoring an infinite multiplier would accept a finite zero, but `0 * Inf + 5` is NaN. -/
theorem nonfiniteSibling_counterexample :
    let row : Row := [.fin 2, .posInf, .fin 5]
    evalInverseMasked nanLib exactOps [row] (fixtureTree 3) (some [1]) [.fin 17] =
      .ok ([.fin 17], [false]) ∧
    degnInvert nanLib (.t .fma) 1 [none, some [.posInf], some [.fin 5]] [.fin 17] =
      .ok (true, [.fin 0]) ∧
    evalRow nanLib exactOps row (replacePath (fixtureTree 3) [1] (.const (.fin 0))) =
      .ok .nan := by
  exact ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

private def finiteThirdQuad : Op :=
  .t (.user 1 (quadOp.eval nanLib) fun i args =>
    if i = 1 ∧ (args.getD 2 .nan).valid = true then approxInv nanLib (route quadOp i args) else none)

private def finiteThirdOps : Ops := [[], [], [], [finiteThirdQuad]]

/-- The converse of `maskedRowSound` without an inverse availability assumption. -/
def unconditionalRowCompleteness : Prop :=
  ∀ (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (loc : Option (List Nat))
    (y vals : List JF) (mask : List Bool) (r : Nat),
    y.length = X.length → evalInverseMasked L ops X t loc y = .ok (vals, mask) →
    r < X.length → (∃ v, rowSpec L ops t loc (X.getD r []) (y.getD r .nan) = .ok (some v)) →
    mask.getD r false = true

theorem unconditionalRowCompleteness_refuted : ¬ unconditionalRowCompleteness := by
  intro h
  let x : Row := [.fin 2, .fin 3, .fin 5, .fin 7]
  let z : Row := [.fin 2, .fin 3, .nan, .fin 7]
  have hb : evalInverseMasked nanLib finiteThirdOps [x, z] (fixtureTree 4)
      (some [1]) [.fin 17, .fin 17] = .ok ([.fin 8, .fin 17], [false, false]) := by
    with_unfolding_all rfl
  have hr : rowSpec nanLib finiteThirdOps (fixtureTree 4) (some [1]) x (.fin 17) =
      .ok (some (.fin 8)) := by with_unfolding_all rfl
  have hf := h nanLib finiteThirdOps [x, z] (fixtureTree 4) (some [1]) [.fin 17, .fin 17]
    [.fin 8, .fin 17] [false, false] 0 rfl hb (by decide) ⟨.fin 8, hr⟩
  cases hf

example :
    let row : Row := [.fin 2, .fin 3, .fin 5, .fin 7]
    let t : Tree JF := .branch 1 [fixtureTree 4, .const (.fin 2), .const (.fin 5)]
    evalRow nanLib exactOps row (replacePath t [1, 2] (.const (.fin (-3)))) = .ok (.fin 39) := by
  dsimp only
  apply exactOpsReproduces_holds nanLib [[.fin 2, .fin 3, .fin 5, .fin 7]] _ [1, 2]
    [.fin 39] [.fin (-3)] [true] 4 4 0
  · simp [Tree.WF, fixtureTree, List.range_succ, nopsOf, exactOps]
  · rfl
  · with_unfolding_all rfl
  · decide
  · rfl

/-- The intended contract with SR's own operator table: every row the mask marks valid is
reproduced by the rewritten tree (`src/EvaluateInverse.jl:102-120`: "Rows outside the
principal branch of a non-injective operator ... are marked invalid"). -/
def maskSound : Prop :=
  ∀ (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (p : List Nat) (y vals : List JF)
    (mask : List Bool) (D nf r : Nat),
    t.WF D (nopsOf ops) nf → y.length = X.length →
    evalInverseMasked L ops X t (some p) y = .ok (vals, mask) → r < X.length →
    mask.getD r false = true →
    evalRow L ops (X.getD r []) (replacePath t p (.const (vals.getD r .nan))) = .ok (y.getD r .nan)

/-- `x1 / x2` with `x2 = 0` on the row. -/
def divOps : Ops := [[], [.b .div]]
/-- The tree `x1 / x2`. -/
def divTree : Tree JF := .branch 1 [.feature 1, .feature 2]

theorem maskSound_refuted : ¬ maskSound := by
  intro h
  have hrun : evalInverseMasked nanLib divOps [[.fin 1, .fin 0]] divTree (some [1]) [.fin 3] =
      .ok ([.fin 0], [true]) := by with_unfolding_all rfl
  have hwf : divTree.WF 2 (nopsOf divOps) 2 := by
    simp [divTree, Tree.WF, nopsOf, divOps]
  have := h nanLib divOps [[.fin 1, .fin 0]] divTree [1] [.fin 3] [.fin 0] [true] 2 2 0 hwf rfl
    hrun (by decide) rfl
  have hbad : evalRow nanLib divOps [.fin 1, .fin 0] (replacePath divTree [1] (.const (.fin 0))) =
      .ok .nan := by with_unfolding_all rfl
  have e : evalRow nanLib divOps [.fin 1, .fin 0] (replacePath divTree [1] (.const (.fin 0))) =
      .ok (.fin 3) := this
  rw [hbad] at e
  cases e

/-- The intended contract that masking never throws: rows whose inversion leaves the domain are
marked invalid "instead of failing" (`src/EvaluateInverse.jl:102-120`). Stated for finite
data, a well-formed tree, and a library whose only throwing calls are Base's `sin`, `cos`,
`tan` on an infinity (`DomainError`, confirmed on Julia 1.12). -/
def maskedNoThrow : Prop :=
  ∀ (L : Lib) (ops : Ops) (X : List Row) (t : Tree JF) (p : List Nat) (y : List JF) (D nf : Nat),
    (∀ f x, (∃ w, L.base f x = .ok w) ∨
      ((f = .sin ∨ f = .cos ∨ f = .tan) ∧ (x = .posInf ∨ x = .negInf))) →
    (∀ x z, ∃ w, L.pow x z = .ok w) → (∀ x z, ∃ w, L.mod x z = .ok w) →
    t.WF D (nopsOf ops) nf → y.length = X.length → (∀ a ∈ y, a.valid = true) →
    (∀ row ∈ X, row.length = nf ∧ ∀ a ∈ row, a.valid = true) →
    ∃ res, evalInverseMasked L ops X t (some p) y = .ok res

/-- A library whose `tan` throws `DomainError` on infinities and is the identity otherwise. -/
def tanLib : Lib :=
  ⟨fun f x => if f = .tan ∧ (x = .posInf ∨ x = .negInf) then
      .error (.domainError "tan(x) is only defined for finite x.") else .ok x,
    fun _ _ => .ok (.fin 1), fun _ _ => .ok (.fin 0), none⟩

/-- Operators `atan` (unary) and `/` (binary). -/
def atanOps : Ops := [[.u .atan], [.b .div]]
/-- The tree `1 / atan(x1)`, inverted at `x1`. -/
def atanTree : Tree JF := .branch 1 [.const (.fin 1), .branch 1 [.feature 1]]

theorem maskedNoThrow_refuted : ¬ maskedNoThrow := by
  intro h
  have hlib : ∀ f x, (∃ w, tanLib.base f x = .ok w) ∨
      ((f = .sin ∨ f = .cos ∨ f = .tan) ∧ (x = .posInf ∨ x = .negInf)) := by
    intro f x
    by_cases hc : f = .tan ∧ (x = .posInf ∨ x = .negInf)
    · exact Or.inr ⟨Or.inr (Or.inr hc.1), hc.2⟩
    · refine Or.inl ⟨x, ?_⟩
      show (if f = .tan ∧ (x = .posInf ∨ x = .negInf) then _ else _) = _
      rw [if_neg hc]
  have hwf : atanTree.WF 2 (nopsOf atanOps) 1 := by
    simp [atanTree, Tree.WF, nopsOf, atanOps]
  obtain ⟨res, hres⟩ := h tanLib atanOps [[.fin 2], [.fin 3]] atanTree [2, 1] [.fin 0, .fin 1] 2 1
    hlib (fun _ _ => ⟨_, rfl⟩) (fun _ _ => ⟨_, rfl⟩) hwf rfl (by decide) (by decide)
  have hthrow : evalInverseMasked tanLib atanOps [[.fin 2], [.fin 3]] atanTree (some [2, 1])
      [.fin 0, .fin 1] = .error (.domainError "tan(x) is only defined for finite x.") := by
    with_unfolding_all rfl
  rw [hthrow] at hres
  cases hres

end SymReg.Backsolve
