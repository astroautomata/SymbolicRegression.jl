import SymReg.Operators.Core

namespace SymReg.Operators
open DynExpr
open DynExpr.Expressions.Sampling (greater)
open SymReg.HofMig (less greaterEqual)

attribute [local semireducible] Rat.add Rat.mul Rat.inv

/-- An error from the underlying operator can reach the caller only inside
the guarded domain. -/
private def unaryGuardsContract : Prop := ∀ (base : Unary → JF → Jl JF) (op : Unary) (x : JF),
  safeUnary base true op x = if domain op x then base op x else .ok .nan

private theorem unaryGuardsContract_holds : unaryGuardsContract := safeUnary_float

private def unaryGuardsLaw : Prop := ∀ (base : Unary → JF → Jl JF) (op : Unary) (x : JF),
  (domain op x = false → ∀ alternate, safeUnary alternate true op x = .ok .nan) ∧
  (domain op x = true → ∀ reply, safeUnary base true op x = reply ↔ base op x = reply)

private theorem unaryGuardsLaw_holds : unaryGuardsLaw := by
  intro base op x
  constructor
  · intro h alternate
    simp [safeUnary_float, h]
  · intro h reply
    simp [safeUnary_float, h]

def unaryGuards : Prop := unaryGuardsContract ∧ unaryGuardsLaw

theorem unaryGuards_holds : unaryGuards := ⟨unaryGuardsContract_holds, unaryGuardsLaw_holds⟩

private def admitted {A B R : Type} (rt : UnaryRuntime A B R) (x : A) : Unary → Prop
  | .log | .log2 | .log10 => rt.greaterZero x = .ok true
  | .log1p => rt.greaterNegUnit x = .ok true
  | .asin | .acos | .atanh => rt.atLeastNegUnit x = .ok true ∧ rt.atMostUnit x = .ok true
  | .acosh => rt.atLeastUnit x = .ok true
  | .sqrt => rt.atLeastZero x = .ok true

private def rejected {A B R : Type} (rt : UnaryRuntime A B R) (x : A) : Unary → Prop
  | .log | .log2 | .log10 => rt.greaterZero x = .ok false
  | .log1p => rt.greaterNegUnit x = .ok false
  | .asin | .acos | .atanh => rt.atLeastNegUnit x = .ok false ∨
      (rt.atLeastNegUnit x = .ok true ∧ rt.atMostUnit x = .ok false)
  | .acosh => rt.atLeastUnit x = .ok false
  | .sqrt => rt.atLeastZero x = .ok false

def unaryNaNCharacterization : Prop := ∀ (A B : Type) (rt : UnaryRuntime A B A) (op : Unary)
    (x nan : A),
  hasUnaryGuard rt.kind = true →
  (safeUnaryTyped rt op x = .ok nan ↔
    (rejected rt x op ∧ rt.typedNaN () = .ok nan) ∨
    (admitted rt x op ∧ ∃ v, rt.checkedBase op x = .ok v ∧ rt.convert v = .ok nan))

theorem unaryNaNCharacterization_holds : unaryNaNCharacterization := by
  intro A B rt op x nan h
  cases op <;>
    simp only [safeUnaryTyped, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bind.bind,
      Except.bind, Pure.pure, Except.pure, rejected, admitted] <;>
    repeat' (split <;> simp_all)

private def standardFloatDomain : Unary → JF → Prop
  | .log, .fin q | .log2, .fin q | .log10, .fin q => 0 < q
  | .log, .posInf | .log2, .posInf | .log10, .posInf => True
  | .log1p, .fin q => -1 < q
  | .log1p, .posInf => True
  | .asin, .fin q | .acos, .fin q | .atanh, .fin q => -1 ≤ q ∧ q ≤ 1
  | .acosh, .fin q => 1 ≤ q
  | .acosh, .posInf => True
  | .sqrt, .fin q => 0 ≤ q
  | .sqrt, .posInf => True
  | _, _ => False

def unaryNaNExactlyOutside : Prop := ∀ (base : Unary → JF → Jl JF),
  (∀ op x, standardFloatDomain op x → ∃ value, value ≠ .nan ∧ base op x = .ok value) →
  ∀ op x, safeUnary base true op x = .ok .nan ↔ ¬ standardFloatDomain op x

private theorem domain_iff_standard (op : Unary) (x : JF) :
    domain op x = true ↔ standardFloatDomain op x := by
  cases op <;> cases x <;>
    simp [domain, standardFloatDomain, greater, greaterEqual] <;> grind

theorem unaryNaNExactlyOutside_holds : unaryNaNExactlyOutside := by
  intro base h op x
  rw [safeUnary_float]
  by_cases hd : domain op x = true
  · obtain ⟨v, hn, hv⟩ := h op x ((domain_iff_standard op x).mp hd)
    simp [hd, hn, hv, ← domain_iff_standard]
  · have he : domain op x = false := Bool.eq_false_iff.mpr hd
    simp [he, hd, ← domain_iff_standard]

/-- Generic methods do not perform the FloatOrDual guards. -/
def genericFallbacks : Prop :=
  (∀ (A B R : Type) (rt : UnaryRuntime A B R) (op : Unary) x,
    rt.kind = .other ∨ rt.kind = .quantity →
    safeUnaryTyped rt op x = rt.genericBase op x) ∧
  ∀ (A B P R : Type) (rt : PowerRuntime A B P R) (x : A) (y : B),
    (rt.baseKind = .other ∨ rt.exponentKind = .other) →
    safePowTyped rt x y = rt.base x y
theorem genericFallbacks_holds : genericFallbacks := by
  constructor
  · intro A B R rt op x h
    rcases h with h | h <;> simp [safeUnaryTyped, hasUnaryGuard, h, Bind.bind, Except.bind]
  · intro A B P R rt x y h
    rcases h with h | h <;> simp [safePowTyped, hasPowerGuard, h]

/-- Logarithms agree on rejection; inverse circular and hyperbolic functions
with the closed symmetric domain also agree on rejection. -/
private def domainConventionsContract : Prop := ∀ x : JF,
  domain .log x = greater x (.fin 0) ∧
  domain .log2 x = greater x (.fin 0) ∧
  domain .log10 x = greater x (.fin 0) ∧
  domain .log1p x = greater x (.fin (-1)) ∧
  domain .asin x = (greaterEqual x (.fin (-1)) && greaterEqual (.fin 1) x) ∧
  domain .acos x = (greaterEqual x (.fin (-1)) && greaterEqual (.fin 1) x) ∧
  domain .atanh x = (greaterEqual x (.fin (-1)) && greaterEqual (.fin 1) x) ∧
  domain .acosh x = greaterEqual x (.fin 1) ∧
  domain .sqrt x = greaterEqual x (.fin 0)

private theorem domainConventionsContract_holds : domainConventionsContract := by intro x; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def domainConventionsLaw : Prop := ∀ x : JF,
  domain .log x = domain .log2 x ∧
  domain .log x = domain .log10 x ∧
  domain .asin x = domain .acos x ∧
  domain .asin x = domain .atanh x ∧
  (domain .log x = true → domain .sqrt x = true) ∧
  (domain .acosh x = true → domain .sqrt x = true)
private theorem domainConventionsLaw_holds : domainConventionsLaw := by
  intro x
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · cases x <;> simp [domain, greater, greaterEqual]
    intro h
    exact Or.inl h
  · cases x <;> simp [domain, greater, greaterEqual]
    intro h
    rcases h with h | rfl
    · exact Or.inl (Rat.not_le.mp fun h0 =>
        (Rat.not_le.mpr (by decide : (0 : Rat) < 1)) (Rat.le_trans (Rat.le_of_lt h) h0))
    · exact Or.inl (by decide)

def domainConventions : Prop := domainConventionsContract ∧ domainConventionsLaw

theorem domainConventions_holds : domainConventions := ⟨domainConventionsContract_holds, domainConventionsLaw_holds⟩

def nanInputRejected : Prop := ∀ (base : Unary → JF → Jl JF) (op : Unary),
  safeUnary base true op .nan = .ok .nan
theorem nanInputRejected_holds : nanInputRejected := by
  intro base op; cases op <;> rfl

/-- Base endpoint values in Julia 1.12. Away from the two
atanh poles, the external implementation stays arbitrary. -/
def poleRuntime (elsewhere : Unary → JF → Jl JF) (op : Unary) (x : JF) : Jl JF :=
  if op = .atanh ∧ x = .fin 1 then .ok .posInf
  else if op = .atanh ∧ x = .fin (-1) then .ok .negInf
  else elsewhere op x

/-- Ordinary float encodings use signed endpoint results and reject all log poles. -/
def poleConventions : Prop := ∀ (elsewhere : Unary → JF → Jl JF) (op : Unary),
  (op = .log ∨ op = .log2 ∨ op = .log10 →
    safeUnary (poleRuntime elsewhere) true op (.fin 0) = .ok .nan) ∧
  safeUnary (poleRuntime elsewhere) true .log1p (.fin (-1)) = .ok .nan ∧
  ∀ positive : Bool,
    safeUnary (poleRuntime elsewhere) true .atanh (.fin (if positive then 1 else -1)) =
      .ok (if positive then .posInf else .negInf)
theorem poleConventions_holds : poleConventions := by
  intro elsewhere op
  refine ⟨?_, rfl, ?_⟩
  · rintro (rfl | rfl | rfl) <;> rfl
  · intro positive; cases positive <;> rfl

private def powerRejection {A B P R : Type} (rt : PowerRuntime A B P R) (x : A) (y : B) : Prop :=
  (rt.isInteger y = .ok true ∧ rt.negativeExponent y = .ok true ∧ rt.zeroBase x = .ok true) ∨
  (rt.isInteger y = .ok false ∧
    ((rt.positiveExponent y = .ok true ∧ rt.negativeBase x = .ok true) ∨
      (rt.positiveExponent y = .ok false ∨
        rt.positiveExponent y = .ok true ∧ rt.negativeBase x = .ok false) ∧
        rt.negativeExponent y = .ok true ∧ rt.nonpositiveBase x = .ok true))

private def powerAdmission {A B P R : Type} (rt : PowerRuntime A B P R) (x : A) (y : B) : Prop :=
  (rt.isInteger y = .ok true ∧ (rt.negativeExponent y = .ok false ∨
    rt.negativeExponent y = .ok true ∧ rt.zeroBase x = .ok false)) ∨
  (rt.isInteger y = .ok false ∧ (rt.positiveExponent y = .ok false ∨
    rt.positiveExponent y = .ok true ∧ rt.negativeBase x = .ok false) ∧
    (rt.negativeExponent y = .ok false ∨
      rt.negativeExponent y = .ok true ∧ rt.nonpositiveBase x = .ok false))

def powerGuards : Prop := ∀ (A B P R : Type) (rt : PowerRuntime A B P R) (x : A) (y : B),
  hasPowerGuard rt.baseKind = true → hasPowerGuard rt.exponentKind = true →
  (∀ e, rt.promoteType () = .error e → safePowTyped rt x y = .error e) ∧
  (∀ promoted, rt.promoteType () = .ok promoted → powerRejection rt x y →
    safePowTyped rt x y = rt.typedNaN promoted) ∧
  (∀ promoted, rt.promoteType () = .ok promoted → powerAdmission rt x y →
    safePowTyped rt x y = rt.base x y)

def powerNaNCharacterization : Prop := ∀ (A B P R : Type) (rt : PowerRuntime A B P R)
    (x : A) (y : B) (nan : R),
  hasPowerGuard rt.baseKind = true → hasPowerGuard rt.exponentKind = true →
  (safePowTyped rt x y = .ok nan ↔
    (∃ promoted, rt.promoteType () = .ok promoted ∧ powerRejection rt x y ∧
      rt.typedNaN promoted = .ok nan) ∨
    (∃ promoted, rt.promoteType () = .ok promoted ∧ powerAdmission rt x y ∧
      rt.base x y = .ok nan))

theorem powerGuards_holds : powerGuards := by
  intro A B P R rt x y hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    simp [safePowTyped, hx, hy, he, Bind.bind, Except.bind]
  · intro t ht h
    rcases h with ⟨hi, hy, hz⟩ | ⟨hi, ⟨hy, hneg⟩ | ⟨hp, hn, hx⟩⟩
    · simp [safePowTyped, ‹hasPowerGuard rt.baseKind = true›,
        ‹hasPowerGuard rt.exponentKind = true›, ht, hi, hy, hz, Bind.bind, Except.bind]
    · simp [safePowTyped, hx, ‹hasPowerGuard rt.exponentKind = true›,
        ht, hi, hy, hneg, Bind.bind, Except.bind]
    · rcases hp with hp | ⟨hp, hnx⟩ <;>
        simp [safePowTyped, ‹hasPowerGuard rt.baseKind = true›,
          ‹hasPowerGuard rt.exponentKind = true›, ht, hi, hp, hn, hx, *, Bind.bind, Except.bind]
  · intro t ht h
    rcases h with ⟨hi, hn | ⟨hn, hz⟩⟩ | ⟨hi, hp, hn⟩
    · simp [safePowTyped, hx, hy, ht, hi, hn, Bind.bind, Except.bind]
    · simp [safePowTyped, hx, hy, ht, hi, hn, hz, Bind.bind, Except.bind]
    · rcases hp with hp | ⟨hp, hb⟩ <;> rcases hn with hn | ⟨hn, hn'⟩ <;>
        simp [safePowTyped, hx, hy, ht, hi, hp, hn, *, Bind.bind, Except.bind]

theorem powerNaNCharacterization_holds : powerNaNCharacterization := by
  intro A B P R rt x y nan hx hy
  have ⟨_, hr, ha⟩ := powerGuards_holds A B P R rt x y hx hy
  constructor
  · intro h
    cases ht : rt.promoteType () with
    | error e => simp [safePowTyped, hx, hy, ht, Bind.bind, Except.bind] at h
    | ok t =>
      simp only [safePowTyped, hx, hy, Bool.true_and, if_true, ht, Bind.bind, Except.bind] at h
      repeat' (split at h <;> try contradiction)
      all_goals simp_all [powerRejection, powerAdmission]
  · rintro (⟨t, ht, h, hn⟩ | ⟨t, ht, h, hn⟩)
    · exact (hr t ht h).trans hn
    · exact (ha t ht h).trans hn

/-- NaN exponent fails every order test, so power delegates. Infinite exponents
reject strictly negative bases but zero with +Inf is delegated. NaN^0 also delegates. -/
def powerSpecialValues : Prop := ∀ (base : JF → JF → Jl JF) (x : JF),
  safePow base (.ok .nan) true x .nan = base x .nan ∧
  ((x = .negInf ∨ ∃ q : Rat, q < 0 ∧ x = .fin q) →
    safePow base (.ok .nan) true x .posInf = .ok .nan ∧
    safePow base (.ok .nan) true x .negInf = .ok .nan) ∧
  safePow base (.ok .nan) true (.fin 0) .posInf = base (.fin 0) .posInf ∧
  safePow base (.ok .nan) true .nan (.fin 0) = base .nan (.fin 0)
theorem powerSpecialValues_holds : powerSpecialValues := by
  intro base x
  refine ⟨?_, ?_, rfl, rfl⟩
  · cases x <;> rfl
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨rfl,rfl⟩
    · simp [safePow_float, rejectsPower, isInteger, less, greater, greaterEqual, hq,
        Rat.le_of_lt hq]

/-- Every negative integer exponent with a zero base is rejected. A floating
signed zero has the same branch tests; JF intentionally merges its two signs. -/
def zeroNegativeInteger : Prop := ∀ (base : JF → JF → Jl JF) (y : JF),
  isInteger y = true → less y (.fin 0) = true →
  safePow base (.ok .nan) true (.fin 0) y = .ok .nan
theorem zeroNegativeInteger_holds : zeroNegativeInteger := by
  intro base y hi hn
  simp [safePow_float, rejectsPower, hi, hn, SymReg.MutateGen.isZero]
example : isInteger (.fin (-2)) = true ∧ less (.fin (-2)) (.fin 0) = true := by decide

private def strongZeroContract : Prop := ∀ (x : JF) (b : Bool),
  boolMul b x = if b then x else .fin 0

private theorem strongZeroContract_holds : strongZeroContract := by intro x b; rfl

private def strongZeroLaw : Prop := ∀ x : JF,
  cond (.fin 0) x = .fin 0 ∧ cond .nan x = .fin 0 ∧
  cond .posInf x = x ∧ relu (relu x) = relu x

private theorem strongZeroLaw_holds : strongZeroLaw := by
  intro x
  exact ⟨rfl, rfl, rfl, by cases h : greater x (.fin 0) <;> simp [relu, boolMul, h]⟩

def strongZero : Prop := strongZeroContract ∧ strongZeroLaw

theorem strongZero_holds : strongZero := ⟨strongZeroContract_holds, strongZeroLaw_holds⟩

private def algebraicWrappersContract : Prop := ∀ x y : JF,
  square x = x*x ∧ cube x = (x*x)*x ∧ plus x y = x+y ∧
  sub x y = x-y ∧ mult x y = x*y ∧ neg x = -x

private theorem algebraicWrappersContract_holds : algebraicWrappersContract := by intro x y; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def algebraicWrappersLaw : Prop := ∀ x y : Rat,
  square (.fin x) = square (neg (.fin x)) ∧
  cube (.fin x) = neg (cube (neg (.fin x))) ∧
  plus (.fin x) (.fin y) = plus (.fin y) (.fin x) ∧
  sub (.fin x) (.fin x) = .fin 0 ∧
  mult (.fin x) (.fin y) = mult (.fin y) (.fin x)

private theorem algebraicWrappersLaw_holds : algebraicWrappersLaw := by
  intro x y
  have hs : (-x) * (-x) = x * x := by simp [Rat.neg_mul, Rat.mul_neg]
  have hc : -(((-x) * (-x)) * (-x)) = x * x * x := by rw [hs]; simp [Rat.mul_neg]
  have ha : x + -x = 0 := by grind
  exact ⟨congrArg JF.fin hs.symm, congrArg JF.fin hc.symm,
    congrArg JF.fin (Rat.add_comm _ _), congrArg JF.fin ha, congrArg JF.fin (Rat.mul_comm _ _)⟩

def algebraicWrappers : Prop := algebraicWrappersContract ∧ algebraicWrappersLaw

theorem algebraicWrappers_holds : algebraicWrappers := ⟨algebraicWrappersContract_holds, algebraicWrappersLaw_holds⟩

/-- Every comparison returns the numeric Boolean indicator, including unordered NaN. -/
def comparisons : Prop := ∀ x y : JF,
  greaterOp x y = (if greater x y then .fin 1 else .fin 0) ∧
  lessOp x y = (if less x y then .fin 1 else .fin 0) ∧
  greaterEqualOp x y = (if greaterEqual x y then .fin 1 else .fin 0) ∧
  lessEqualOp x y = (if greaterEqual y x then .fin 1 else .fin 0)
theorem comparisons_holds : comparisons := by intro x y; exact ⟨rfl,rfl,rfl,rfl⟩

def conditionalLogic : Prop :=
  (∀ x y : JF,
    cond x y = (if greater x (.fin 0) then y else .fin 0) ∧
    relu x = (if greater x (.fin 0) then x else .fin 0)) ∧
  ∀ (compare : Nat → Jl Bool) (conjunction : Bool) x y,
    (∀ e, compare x = .error e →
      logicalBinary compare (fun _ => .ok 1) (fun b n => .ok (if b then n else 0))
        conjunction x y = .error e) ∧
    (∀ a e, compare x = .ok a → compare y = .error e →
      logicalBinary compare (fun _ => .ok 1) (fun b n => .ok (if b then n else 0))
        conjunction x y = .error e) ∧
    (∀ a b, compare x = .ok a → compare y = .ok b →
      logicalBinary compare (fun _ => .ok 1) (fun b n => .ok (if b then n else 0))
        conjunction x y = .ok (if (if conjunction then a ∧ b else a ∨ b) then 1 else 0))
theorem conditionalLogic_holds : conditionalLogic := by
  refine ⟨fun _ _ => ⟨rfl,rfl⟩, ?_⟩
  intro compare conjunction x y
  refine ⟨?_, ?_, ?_⟩
  · intro e h; simp [logicalBinary, h, Bind.bind, Except.bind]
  · intro a e hx hy; simp [logicalBinary, hx, hy, Bind.bind, Except.bind]
  · intro a b hx hy
    cases conjunction <;> cases a <;> cases b <;>
      simp [logicalBinary, hx, hy, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- Masking is actual Julia behavior: NaN is false as a condition and an inactive
branch masks NaN/Inf in its value. No NaN-propagation claim is imposed on cond. -/
def nonfiniteConditions : Prop := ∀ y : JF,
  cond .nan y = .fin 0 ∧ relu .nan = .fin 0 ∧
  greaterOp .nan y = .fin 0 ∧ greaterOp y .nan = .fin 0 ∧
  lessOp .nan y = .fin 0 ∧ lessOp y .nan = .fin 0 ∧
  greaterEqualOp .nan y = .fin 0 ∧ greaterEqualOp y .nan = .fin 0 ∧
  lessEqualOp .nan y = .fin 0 ∧ lessEqualOp y .nan = .fin 0
theorem nonfiniteConditions_holds : nonfiniteConditions := by
  intro y; cases y <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def gammaResults : Prop := ∀ (A B : Type) (base : A → Jl B) infinite nan convert x,
  (∀ e, base x = .error e → gamma base infinite nan convert x = .error e) ∧
  (∀ out e, base x = .ok out → infinite out = .error e →
    gamma base infinite nan convert x = .error e) ∧
  (∀ out, base x = .ok out → infinite out = .ok true →
    gamma base infinite nan convert x = nan ()) ∧
  (∀ out, base x = .ok out → infinite out = .ok false →
    gamma base infinite nan convert x = convert out)
theorem gammaResults_holds : gammaResults := by
  intro A B base infinite nan convert x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e h; simpa [gamma, h, Bind.bind, Except.bind]
  · intro out e h hi; simpa [gamma, h, hi, Bind.bind, Except.bind]
  · intro out h hi; simpa [gamma, h, hi, Bind.bind, Except.bind]
  · intro out h hi; simpa [gamma, h, hi, Bind.bind, Except.bind]

/-- In Julia 1.12 with SpecialFunctions, gamma(-1.0)
raises DomainError. All other inputs are left arbitrary, rather than approximated. -/
def gammaRuntime (elsewhere : JF → Jl JF) (x : JF) : Jl JF :=
  if x = .fin (-1) then .error (.domainError "NaN result for non-NaN input") else elsewhere x

/-- Safety expectation for the package gamma wrapper: a real scalar input
produces a value (NaN at a pole), without leaking a library DomainError. -/
def gammaTotal : Prop := ∀ (elsewhere : JF → Jl JF) (x : JF),
  ∃ value, gamma (gammaRuntime elsewhere)
    (fun v => .ok (v == .posInf || v == .negInf)) (fun _ => .ok .nan) Except.ok x = .ok value
theorem gammaTotal_refuted : ¬ gammaTotal := by
  intro h
  obtain ⟨value, hv⟩ := h (fun _ => .ok (.fin 1)) (.fin (-1))
  simp [gamma, gammaRuntime, Bind.bind, Except.bind] at hv

def clippingFormula : Prop := ∀ (modulo : JF → JF → Jl JF) (atanh : JF → Jl JF) (x : Rat),
  (∀ a r : Rat, 0 ≤ r → r < 2 → (∃ k : Int, a - r = 2 * (k : Rat)) →
    modulo (.fin a) (.fin 2) = .ok (.fin r)) →
  ∀ wrapped : Rat, -1 ≤ wrapped → wrapped < 1 →
    (∃ k : Int, x - wrapped = 2 * (k : Rat)) →
    atanhClip modulo atanh (.fin x) = atanh (.fin wrapped)

theorem clippingFormula_holds : clippingFormula := by
  intro modulo atanh x hm wrapped hlo hhi hmultiples
  have hlo' : 0 ≤ wrapped + 1 := by grind
  have hhi' : wrapped + 1 < 2 := by grind
  have hm' : ∃ k : Int, x + 1 - (wrapped + 1) = 2 * (k : Rat) := by
    obtain ⟨k, hk⟩ := hmultiples
    exact ⟨k, by grind⟩
  have h := hm (x + 1) (wrapped + 1) hlo' hhi' hm'
  have hw : JF.fin (wrapped + 1) - .fin 1 = .fin wrapped := by
    change JF.fin (wrapped + 1 + -(1 : Rat)) = .fin wrapped
    congr 1
    grind
  unfold atanhClip
  change (do
    let r ← modulo (.fin (x + 1)) (.fin 2)
    let v ← atanh (r - JF.fin 1)
    (pure (v * JF.fin 1) : Jl JF)) = _
  simp only [h, Bind.bind, Except.bind, hw]
  cases he : atanh (.fin wrapped) with
  | error e => rfl
  | ok v =>
    cases v with
    | fin q => change Except.ok (JF.fin (q * 1)) = (Except.ok (.fin q) : Jl JF); rw [Rat.mul_one]
    | nan | posInf | negInf => rfl

example : -1 ≤ (-1 : Rat) ∧ (-1 : Rat) < 1 ∧
    ∃ k : Int, (1 : Rat) - (-1) = 2 * (k : Rat) := by
  exact ⟨by decide +kernel, by decide +kernel, 1, by decide +kernel⟩

/-- In Julia 1.12, mod(-1,2)=1, rem(-1,2)=-1, atanh(0)=0,
and atanh(-2) throws DomainError. Other external inputs remain arbitrary. -/
def wrappingRuntime (remainder : Bool) (elsewhere : JF → JF → Jl JF) (x y : JF) : Jl JF :=
  if x = .fin (-1) ∧ y = .fin 2 then
    .ok (if remainder then .fin (-1) else .fin 1)
  else elsewhere x y

def clippingAtanhRuntime (elsewhere : JF → Jl JF) (x : JF) : Jl JF :=
  if x = .fin 0 then .ok (.fin 0)
  else if x = .fin (-2) then .error (.domainError "atanh outside [-1,1]")
  else elsewhere x

/-- The adjacent comment `src/Operators.jl:20` claims equality with the Julia
percent/rem expression for every input, including x below -1. -/
def clippingComment : Prop := ∀ (modulo remainder : JF → JF → Jl JF)
    (atanh : JF → Jl JF) (x : JF),
  atanhClip (wrappingRuntime false modulo) (clippingAtanhRuntime atanh) x =
    (do
      let m ← wrappingRuntime true remainder (x + .fin 1) (.fin 2)
      clippingAtanhRuntime atanh (m - .fin 1))
theorem clippingComment_refuted : ¬ clippingComment := by
  intro h
  have hc := h (fun _ _ => .ok (.fin 0)) (fun _ _ => .ok (.fin 0))
    (fun _ => .ok (.fin 0)) (.fin (-2))
  have hn : atanhClip (wrappingRuntime false (fun _ _ => .ok (.fin 0)))
      (clippingAtanhRuntime (fun _ => .ok (.fin 0))) (.fin (-2)) ≠
      (do
        let m ← wrappingRuntime true (fun _ _ => .ok (.fin 0))
          (JF.fin (-2) + .fin 1) (.fin 2)
        clippingAtanhRuntime (fun _ => .ok (.fin 0)) (m - .fin 1)) := by decide
  exact hn hc

def deprecatedForwarding : Prop := ∀ (A B P R : Type) (depwarn : String → Jl Unit)
    (rt : PowerRuntime A B P R) (x : A) (y : B),
  (depwarn "pow" = .ok () → pow depwarn rt x y = safePowTyped rt x y) ∧
  (depwarn "pow_abs" = .ok () → powAbs depwarn rt x y = safePowTyped rt x y) ∧
  (∀ e, depwarn "pow" = .error e → pow depwarn rt x y = .error e) ∧
  (∀ e, depwarn "pow_abs" = .error e → powAbs depwarn rt x y = .error e)
theorem deprecatedForwarding_holds : deprecatedForwarding := by
  intro A B P R depwarn rt x y
  exact ⟨fun h => by simp [pow, h, Bind.bind, Except.bind],
    fun h => by simp [powAbs, h, Bind.bind, Except.bind],
    fun e h => by simp [pow, h, Bind.bind, Except.bind],
    fun e h => by simp [powAbs, h, Bind.bind, Except.bind]⟩

/-- Every listed unary base maps to its safe implementation and printed name;
the arity-one alias returns that same base identity. -/
def unaryTables : Prop := ∀ op : Unary,
  getSafeOp (safeId op - 99) = safeId op ∧
  printedName (safeId op) = some (unaryName op) ∧
  operatorAlias (safeId op) 1 = some (safeId op - 99)
theorem unaryTables_holds : unaryTables := by intro op; cases op <;> decide

/-- All five binary mappings and aliases agree. Their display tables distinguish
saved power names from pretty-only comparison names. -/
def binaryTables : Prop := ∀ op : Nat, 5 ≤ op → op ≤ 9 →
  let base := if op = 5 then 5 else op + 1
  getSafeOp base = op + 100 ∧ operatorAlias (op + 100) 2 = some base ∧
  (if op = 5 then printedName (op + 100) = some "^" else
    printedName (op + 100) = none ∧
    prettyName (op + 100) =
      some (if op = 6 then ">" else if op = 7 then "<" else if op = 8 then ">=" else "<="))
theorem binaryTables_holds : binaryTables := by
  intro op h₁ h₂
  have : op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 := by omega
  rcases this with h|h|h|h|h <;> subst op <;> decide
example : 5 ≤ (5 : Nat) ∧ (5 : Nat) ≤ 9 := by decide

/-- No unlisted user function identity is changed by get_safe_op. -/
def mappingFallback : Prop := ∀ op : Nat,
  ¬ (op = 5 ∨ (7 ≤ op ∧ op ≤ 19)) → getSafeOp op = op
theorem mappingFallback_holds : mappingFallback := by
  intro op h; simp [getSafeOp, h]
example : ¬ ((200 : Nat) = 5 ∨ (7 ≤ (200 : Nat) ∧ (200 : Nat) ≤ 19)) := by decide

/-- Arity is part of alias dispatch: unary safe functions have no binary override,
and binary safe functions have no unary override. -/
def aliasArity : Prop := ∀ (op : Unary),
  operatorAlias (safeId op) 2 = none ∧ operatorAlias 105 1 = none
theorem aliasArity_holds : aliasArity := by intro op; cases op <;> decide


/-! ## Safe operator derivatives (`src/Operators.jl:98-162,204-207`) -/

private theorem derivSteps_safeLogDeriv (n : Nat) (steps : List Nat)
    (hall : ∀ i ∈ steps, i = 1) :
    derivSteps 1 steps (.safeLogDeriv n) = some (.safeLogDeriv (n + steps.length)) := by
  induction steps generalizing n with
  | nil => simp [derivSteps]
  | cons hd tl ih =>
    have hhd : hd = 1 := hall hd (by simp)
    subst hhd
    have htl : ∀ i ∈ tl, i = 1 := fun i hi => hall i (by simp [hi])
    simp only [derivSteps, operatorDerivative, List.length_cons]
    rw [ih (n + 1) htl]
    congr 2; omega

private theorem derivSteps_safeLog_bad (n : Nat) (steps : List Nat)
    (hbad : ∃ i ∈ steps, i ≠ 1) :
    derivSteps 1 steps (.safeLogDeriv n) = none := by
  induction steps generalizing n with
  | nil => rcases hbad with ⟨_, h, _⟩; simp at h
  | cons hd tl ih =>
    by_cases h1 : hd = 1
    · subst h1
      rcases hbad with ⟨i, hi, hne⟩
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hmem
      · exact absurd rfl hne
      · simp only [derivSteps, operatorDerivative]
        exact ih (n + 1) ⟨i, hmem, hne⟩
    · cases hd with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => exact absurd rfl h1
        | succ _ => rfl

private theorem derivSteps_safePowDeriv (a b : Nat) (steps : List Nat)
    (hall : ∀ i ∈ steps, i = 1 ∨ i = 2) :
    derivSteps 2 steps (.safePowDeriv a b) =
      some (.safePowDeriv (a + steps.count 1) (b + steps.count 2)) := by
  induction steps generalizing a b with
  | nil => simp [derivSteps]
  | cons hd tl ih =>
    have htl : ∀ i ∈ tl, i = 1 ∨ i = 2 := fun i hi => hall i (by simp [hi])
    rcases hall hd (by simp) with rfl | rfl
    · simp [derivSteps, operatorDerivative, ih (a + 1) b htl]
      omega
    · simp [derivSteps, operatorDerivative, ih a (b + 1) htl]
      omega

private theorem derivSteps_safePow_bad (a b : Nat) (steps : List Nat)
    (hbad : ∃ i ∈ steps, i ≠ 1 ∧ i ≠ 2) :
    derivSteps 2 steps (.safePowDeriv a b) = none := by
  induction steps generalizing a b with
  | nil => rcases hbad with ⟨_, h, _⟩; simp at h
  | cons hd tl ih =>
    by_cases h1 : hd = 1
    · subst h1
      rcases hbad with ⟨i, hi, hne1, hne2⟩
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hmem
      · exact absurd rfl hne1
      · simp only [derivSteps, operatorDerivative]
        exact ih (a + 1) b ⟨i, hmem, hne1, hne2⟩
    · by_cases h2 : hd = 2
      · subst h2
        rcases hbad with ⟨i, hi, hne1, hne2⟩
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hmem
        · exact absurd rfl hne2
        · simp only [derivSteps, operatorDerivative]
          exact ih a (b + 1) ⟨i, hmem, hne1, hne2⟩
      · cases hd with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => exact absurd rfl h1
          | succ k =>
            cases k with
            | zero => exact absurd rfl h2
            | succ _ => rfl

private theorem count12_eq_length (steps : List Nat) (hall : ∀ i ∈ steps, i = 1 ∨ i = 2) :
    steps.count 1 + steps.count 2 = steps.length := by
  induction steps with
  | nil => simp
  | cons hd tl ih =>
    have htl := ih (fun i hi => hall i (by simp [hi]))
    rcases hall hd (by simp) with rfl | rfl <;> simp <;> omega

/-- Repeated differentiation of `safe_log` stays in `SafeLogDerivative{N}` with `N ≥ 1`,
and repeated differentiation of `safe_pow` stays in `SafePowDerivative{A,B}` with `A + B ≥ 1`.
Invalid argument indices terminate with `none`. -/
def derivTransitionClosure : Prop :=
  (∀ steps : List Nat, steps ≠ [] → (∀ i ∈ steps, i = 1) →
    derivSteps 1 steps .safeLog = some (.safeLogDeriv steps.length) ∧ 1 ≤ steps.length) ∧
  (∀ steps : List Nat, (∃ i ∈ steps, i ≠ 1) → derivSteps 1 steps .safeLog = none) ∧
  (∀ steps : List Nat, steps ≠ [] → (∀ i ∈ steps, i = 1 ∨ i = 2) →
    derivSteps 2 steps .safePow = some (.safePowDeriv (steps.count 1) (steps.count 2)) ∧
    1 ≤ steps.count 1 + steps.count 2 ∧
    steps.count 1 + steps.count 2 = steps.length) ∧
  (∀ steps : List Nat, (∃ i ∈ steps, i ≠ 1 ∧ i ≠ 2) → derivSteps 2 steps .safePow = none)

theorem derivTransitionClosure_holds : derivTransitionClosure := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro steps hne hall
    cases steps with
    | nil => exact absurd rfl hne
    | cons hd tl =>
      have hhd : hd = 1 := hall hd (by simp)
      subst hhd
      have htl : ∀ i ∈ tl, i = 1 := fun i hi => hall i (by simp [hi])
      simp only [derivSteps, operatorDerivative, List.length_cons]
      rw [derivSteps_safeLogDeriv 1 tl htl]
      exact ⟨by congr 2; omega, by omega⟩
  · intro steps hbad
    cases steps with
    | nil => rcases hbad with ⟨_, h, _⟩; simp at h
    | cons hd tl =>
      by_cases h1 : hd = 1
      · subst h1
        rcases hbad with ⟨i, hi, hne⟩
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hmem
        · exact absurd rfl hne
        · simp only [derivSteps, operatorDerivative]
          exact derivSteps_safeLog_bad 1 tl ⟨i, hmem, hne⟩
      · cases hd with
        | zero => rfl
        | succ m =>
          cases m with
          | zero => exact absurd rfl h1
          | succ _ => rfl
  · intro steps hne hall
    cases steps with
    | nil => exact absurd rfl hne
    | cons hd tl =>
      have hlen := count12_eq_length (hd :: tl) hall
      have htl : ∀ i ∈ tl, i = 1 ∨ i = 2 := fun i hi => hall i (by simp [hi])
      rcases hall hd (by simp) with rfl | rfl
      · simp only [derivSteps, operatorDerivative]
        rw [derivSteps_safePowDeriv 1 0 tl htl]
        have hc1 : (1 :: tl).count 1 = tl.count 1 + 1 := by simp
        have hc2 : (1 :: tl).count 2 = tl.count 2 := by simp
        refine ⟨?_, by omega, hlen⟩
        rw [hc1, hc2]; congr 2 <;> omega
      · simp only [derivSteps, operatorDerivative]
        rw [derivSteps_safePowDeriv 0 1 tl htl]
        have hc1 : (2 :: tl).count 1 = tl.count 1 := by simp
        have hc2 : (2 :: tl).count 2 = tl.count 2 + 1 := by simp
        refine ⟨?_, by omega, hlen⟩
        rw [hc1, hc2]; congr 2 <;> omega
  · intro steps hbad
    cases steps with
    | nil => rcases hbad with ⟨_, h, _⟩; simp at h
    | cons hd tl =>
      by_cases h1 : hd = 1
      · subst h1
        rcases hbad with ⟨i, hi, hne1, hne2⟩
        simp only [List.mem_cons] at hi
        rcases hi with rfl | hmem
        · exact absurd rfl hne1
        · simp only [derivSteps, operatorDerivative]
          exact derivSteps_safePow_bad 1 0 tl ⟨i, hmem, hne1, hne2⟩
      · by_cases h2 : hd = 2
        · subst h2
          rcases hbad with ⟨i, hi, hne1, hne2⟩
          simp only [List.mem_cons] at hi
          rcases hi with rfl | hmem
          · exact absurd rfl hne2
          · simp only [derivSteps, operatorDerivative]
            exact derivSteps_safePow_bad 0 1 tl ⟨i, hmem, hne1, hne2⟩
        · cases hd with
          | zero => rfl
          | succ m =>
            cases m with
            | zero => exact absurd rfl h1
            | succ k =>
              cases k with
              | zero => exact absurd rfl h2
              | succ _ => rfl

example : [1] ≠ ([] : List Nat) ∧ ∀ i ∈ ([1] : List Nat), i = 1 := by decide
example : [1, 2] ≠ ([] : List Nat) ∧ ∀ i ∈ ([1, 2] : List Nat), i = 1 ∨ i = 2 := by decide
example : ∃ i ∈ ([2] : List Nat), i ≠ 1 := by decide
example : ∃ i ∈ ([3] : List Nat), i ≠ 1 ∧ i ≠ 2 := by decide

/-- Schwarz symmetry of mixed partials for `safe_pow` and every `SafePowDerivative{A,B}`:
differentiating in `(1, 2)` or `(2, 1)` gives the same operator, and any two sequences of
argument-1/2 differentiations with equal counts produce the same operator. -/
def derivSchwarzSymmetry : Prop :=
  (∀ op : DerivOp,
    (op = .safePow ∨ ∃ a b, op = .safePowDeriv a b) →
    derivSteps 2 [1, 2] op = derivSteps 2 [2, 1] op ∧
    ∃ a' b', derivSteps 2 [1, 2] op = some (.safePowDeriv a' b')) ∧
  (∀ (op : DerivOp) (s₁ s₂ : List Nat),
    (op = .safePow ∨ ∃ a b, op = .safePowDeriv a b) →
    (∀ i ∈ s₁, i = 1 ∨ i = 2) → (∀ i ∈ s₂, i = 1 ∨ i = 2) →
    s₁.count 1 = s₂.count 1 → s₁.count 2 = s₂.count 2 →
    derivSteps 2 s₁ op = derivSteps 2 s₂ op)

theorem derivSchwarzSymmetry_holds : derivSchwarzSymmetry := by
  constructor
  · intro op hop
    rcases hop with rfl | ⟨a, b, rfl⟩
    · exact ⟨rfl, 1, 1, rfl⟩
    · exact ⟨rfl, a + 1, b + 1, rfl⟩
  · intro op s₁ s₂ hop h₁ h₂ hc₁ hc₂
    rcases hop with rfl | ⟨a, b, rfl⟩
    · have hl₁ := count12_eq_length s₁ h₁
      have hl₂ := count12_eq_length s₂ h₂
      cases s₁ with
      | nil =>
        cases s₂ with
        | nil => rfl
        | cons _ _ =>
          simp only [List.count_nil, List.length_nil, List.length_cons] at hl₁ hl₂ hc₁ hc₂
          omega
      | cons x₁ t₁ =>
        cases s₂ with
        | nil =>
          simp only [List.count_nil, List.length_nil, List.length_cons] at hl₁ hl₂ hc₁ hc₂
          omega
        | cons x₂ t₂ =>
          have h₁' := (derivTransitionClosure_holds.2.2.1 (x₁ :: t₁) (by simp) h₁).1
          have h₂' := (derivTransitionClosure_holds.2.2.1 (x₂ :: t₂) (by simp) h₂).1
          rw [h₁', h₂', hc₁, hc₂]
    · rw [derivSteps_safePowDeriv a b s₁ h₁, derivSteps_safePowDeriv a b s₂ h₂, hc₁, hc₂]

example : (DerivOp.safePow = .safePow ∨ ∃ a b, DerivOp.safePow = .safePowDeriv a b) ∧
    (∀ i ∈ ([1, 2] : List Nat), i = 1 ∨ i = 2) ∧
    (∀ i ∈ ([2, 1] : List Nat), i = 1 ∨ i = 2) ∧
    ([1, 2] : List Nat).count 1 = ([2, 1] : List Nat).count 1 ∧
    ([1, 2] : List Nat).count 2 = ([2, 1] : List Nat).count 2 :=
  ⟨Or.inl rfl, by decide, by decide, by decide, by decide⟩

private theorem logDerivCoeffLoop_neg (c : Rat) (k : Nat) :
    logDerivCoeffLoop (-c) k = -(logDerivCoeffLoop c k) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [logDerivCoeffLoop, ih, Rat.neg_mul]

private theorem rat_natCast_ne_zero (n : Nat) (h : 1 ≤ n) : ((n : Nat) : Rat) ≠ 0 := by
  intro h0
  have hnum : (n : Int) = 0 := congrArg Rat.num h0
  omega

/-- `_log_deriv_coeff` satisfies `c_{n+1} = -n * c_n` and `c_n ≠ 0` for all `n ≥ 1`. -/
def logDerivCoeffRecurrence : Prop := ∀ n : Nat, 1 ≤ n →
  logDerivCoeff (n + 1) = -((n : Nat) : Rat) * logDerivCoeff n ∧
  logDerivCoeff n ≠ 0

theorem logDerivCoeffRecurrence_holds : logDerivCoeffRecurrence := by
  have hrec : ∀ n : Nat, 1 ≤ n → logDerivCoeff (n + 1) = -((n : Nat) : Rat) * logDerivCoeff n := by
    intro n hn
    cases n with
    | zero => omega
    | succ m =>
      unfold logDerivCoeff
      have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
      have hsub2 : m + 1 - 1 = m := by omega
      rw [hsub1, hsub2]
      simp only [logDerivCoeffLoop]
      cases hm : ((m + 1) % 2 == 1)
      · have hmod' : ((m + 1 + 1) % 2 == 1) = true := by
          simp only [beq_eq_false_iff_ne, ne_eq] at hm
          simp only [beq_iff_eq]; omega
        simp only [hmod', ↓reduceIte]
        have hneg : (1 : Rat) = -(-1 : Rat) := by decide
        rw [hneg, logDerivCoeffLoop_neg]
        grind
      · have hmod' : ((m + 1 + 1) % 2 == 1) = false := by
          simp only [beq_iff_eq] at hm
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        simp only [hmod', Bool.false_eq_true, ↓reduceIte, logDerivCoeffLoop_neg]
        grind
  intro n hn
  refine ⟨hrec n hn, ?_⟩
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ k =>
      rw [hrec (k + 1) (by omega)]
      have hne1 : -(((k + 1 : Nat) : Rat)) ≠ 0 := by
        intro h
        exact rat_natCast_ne_zero (k + 1) (by omega) (by grind)
      have hne2 : logDerivCoeff (k + 1) ≠ 0 := ih (by omega)
      intro hmul
      rcases Rat.mul_eq_zero.mp hmul with h1 | h2
      · exact hne1 h1
      · exact hne2 h2

example : 1 ≤ (1 : Nat) := by decide

private theorem fallingFactorialLoop_root (m k : Nat) (h : m ≤ k) :
    fallingFactorialLoop (m : Rat) (m : Rat) k = 0 := by
  induction k with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    rfl
  | succ j ih =>
    by_cases hle : m ≤ j
    · simp only [fallingFactorialLoop, ih hle, Rat.zero_mul]
    · have hm : m = j + 1 := by omega
      subst hm
      simp only [fallingFactorialLoop]
      rw [Rat.sub_self, Rat.mul_zero]

/-- `prod(ntuple(k -> y - (k - 1), Val(A))) = 0` for every natural `m < A`, and for `A ≥ 1`
`powPolyCoeffs A 0 y = [fallingFactorial A y]`. -/
def fallingFactorialRootsAndPowPolyBase : Prop :=
  (∀ a m : Nat, m < a → fallingFactorial a (m : Rat) = 0) ∧
  (∀ (a : Nat) (y : Rat), 1 ≤ a → powPolyCoeffs a 0 y = [fallingFactorial a y])

theorem fallingFactorialRootsAndPowPolyBase_holds : fallingFactorialRootsAndPowPolyBase := by
  constructor
  · intro a m hlt
    unfold fallingFactorial
    exact fallingFactorialLoop_root m (a - 1) (by omega)
  · intro a y ha
    induction a with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        simp [powPolyCoeffs, powPolyInit, powPolyStep, powPolyStepAux,
          fallingFactorial, fallingFactorialLoop]
        grind
      | succ j =>
        have hj := ih (by omega)
        change powPolyStep (y - ((j + 1 : Nat) : Rat)) (powPolyCoeffs (j + 1) 0 y) =
          [fallingFactorial (j + 2) y]
        rw [hj]
        simp only [powPolyStep, powPolyStepAux, fallingFactorial]
        have hsub1 : j + 2 - 1 = j + 1 := by omega
        have hsub2 : j + 1 - 1 = j := by omega
        rw [hsub1, hsub2]
        simp only [fallingFactorialLoop]
        congr 1
        exact Rat.mul_comm _ _

example : (0 : Nat) < 1 := by decide
example : 1 ≤ (1 : Nat) := by decide

private theorem evalPoly_cons (c : Rat) (cs : List Rat) (L : Rat) :
    evalPoly (c :: cs) L = evalPoly cs L * L + c := by
  cases cs with
  | nil => simp [evalPoly, Rat.zero_mul, Rat.zero_add]
  | cons _ _ => rfl

private theorem evalPoly_powPolyInit (b : Nat) (L : Rat) :
    evalPoly (powPolyInit b) L = L ^ b := by
  induction b with
  | zero => simp [powPolyInit, evalPoly]
  | succ m ih =>
    have hinit : powPolyInit (m + 1) = 0 :: powPolyInit m := by
      simp [powPolyInit, List.replicate_succ]
    rw [hinit, evalPoly_cons, ih, Rat.add_zero, Rat.pow_succ]

private theorem evalPoly_powPolyStepAux (yk L : Rat) (i : Nat) (c : List Rat) :
    evalPoly (powPolyStepAux yk i c) L =
      yk * evalPoly c L + evalPoly (polyDerivLAux i c.tail) L := by
  induction c generalizing i with
  | nil => simp [powPolyStepAux, polyDerivLAux, evalPoly, Rat.mul_zero, Rat.add_zero]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [powPolyStepAux, polyDerivLAux, evalPoly, Rat.add_zero]
    | cons b tl =>
      simp only [powPolyStepAux, List.tail_cons, polyDerivLAux]
      rw [evalPoly_cons, ih (i + 1)]
      simp only [evalPoly_cons, List.tail_cons]
      grind

private theorem powPolyCoeffs_length (a b : Nat) (y : Rat) :
    (powPolyCoeffs a b y).length = b + 1 := by
  have hstep : ∀ yk i (c : List Rat), (powPolyStepAux yk i c).length = c.length := by
    intro yk i c
    induction c generalizing i with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b tl => simp [powPolyStepAux, ih (i + 1)]
  induction a with
  | zero => simp [powPolyCoeffs, powPolyInit]
  | succ k ih => simp [powPolyCoeffs, powPolyStep, hstep, ih]

private theorem powPolyDerivYCoeffs_length (a b : Nat) (y : Rat) :
    (powPolyDerivYCoeffs a b y).length = b + 1 := by
  have hstep : ∀ yk i (c d : List Rat), c.length = d.length →
      (powPolyStepDerivYAux yk i c d).length = c.length := by
    intro yk i c
    induction c generalizing i with
    | nil => intro d _; rfl
    | cons a rest ih =>
      intro d hlen
      cases rest with
      | nil =>
        cases d with
        | nil => simp at hlen
        | cons d0 drest =>
          cases drest with
          | nil => rfl
          | cons _ _ => simp at hlen
      | cons b tl =>
        cases d with
        | nil => simp at hlen
        | cons d0 drest =>
          cases drest with
          | nil => simp at hlen
          | cons d1 dtl =>
            simp only [powPolyStepDerivYAux, List.length_cons]
            have hsub : (b :: tl).length = (d1 :: dtl).length := by
              simp only [List.length_cons] at hlen ⊢; omega
            rw [ih (i + 1) (d1 :: dtl) hsub]; rfl
  induction a with
  | zero => simp [powPolyDerivYCoeffs]
  | succ k ih =>
    simp only [powPolyDerivYCoeffs]
    rw [hstep _ _ _ _ (by rw [powPolyCoeffs_length, ih]), powPolyCoeffs_length]

private theorem powPolyStepAux_getLast? (yk : Rat) (i : Nat) (c : List Rat) (v : Rat)
    (hl : c.getLast? = some v) :
    (powPolyStepAux yk i c).getLast? = some (yk * v) := by
  induction c generalizing i with
  | nil => simp at hl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hl
      simp [powPolyStepAux]
    | cons b tl =>
      simp only [List.getLast?_cons_cons] at hl
      simp only [powPolyStepAux, List.getLast?_cons]
      rw [ih (i + 1) hl]
      rfl

private theorem powPolyCoeffs_leading (a b : Nat) (y : Rat) (ha : 1 ≤ a) :
    (powPolyCoeffs a b y).getLast? = some (fallingFactorial a y) := by
  induction a with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hinit : (powPolyInit b).getLast? = some 1 := by
        simp [powPolyInit]
      simp only [powPolyCoeffs, powPolyStep, fallingFactorial]
      rw [powPolyStepAux_getLast? _ 1 _ 1 hinit]
      change some ((y - (0 : Rat)) * 1) = some (fallingFactorialLoop y y 0)
      simp only [fallingFactorialLoop]
      congr 1; grind
    | succ j =>
      have hprev := ih (by omega)
      change (powPolyStep (y - ((j + 1 : Nat) : Rat)) (powPolyCoeffs (j + 1) b y)).getLast? =
        some (fallingFactorial (j + 2) y)
      simp only [powPolyStep]
      rw [powPolyStepAux_getLast? _ 1 _ _ hprev]
      simp only [fallingFactorial]
      have hsub1 : j + 2 - 1 = j + 1 := by omega
      have hsub2 : j + 1 - 1 = j := by omega
      rw [hsub1, hsub2]
      simp only [fallingFactorialLoop]
      congr 1; exact Rat.mul_comm _ _

private theorem evalPoly_addPoly (c d : List Rat) (L : Rat) :
    evalPoly (addPoly c d) L = evalPoly c L + evalPoly d L := by
  induction c generalizing d with
  | nil => simp [addPoly, evalPoly, Rat.zero_add]
  | cons a as ih =>
    cases d with
    | nil => simp [addPoly, evalPoly, Rat.add_zero]
    | cons b bs =>
      simp only [addPoly]
      rw [evalPoly_cons, evalPoly_cons, evalPoly_cons, ih bs]
      grind

private theorem addPoly_zero_right (c : List Rat) (n : Nat) :
    addPoly c (List.replicate n 0) =
      if c.length ≥ n then c else c ++ List.replicate (n - c.length) 0 := by
  induction c generalizing n with
  | nil =>
    cases n with
    | zero => simp [addPoly]
    | succ m => simp [addPoly]
  | cons a as ih =>
    cases n with
    | zero => simp [addPoly]
    | succ m =>
      simp only [List.replicate_succ, addPoly, Rat.add_zero, List.length_cons]
      rw [ih m]
      by_cases h : as.length ≥ m
      · have h' : as.length + 1 ≥ m + 1 := by omega
        simp [h, h']
      · have h' : ¬ (as.length + 1 ≥ m + 1) := by omega
        have hsub : m + 1 - (as.length + 1) = m - as.length := by omega
        simp [h, h', hsub]

private theorem rat_natCast_succ (i : Nat) : (((i + 1 : Nat) : Rat)) = (i : Rat) + 1 := by
  grind

private theorem powPolyStepAux_shiftAdd (yk : Rat) (i : Nat) (c0 : Rat)
    (cs ds : List Rat) (hlen : cs.length = ds.length) :
    powPolyStepAux yk (i + 1) (addPoly (c0 :: cs) ds) =
      addPoly (powPolyStepAux yk i (c0 :: cs)) (powPolyStepDerivYAux yk (i + 1) cs ds) := by
  induction cs generalizing i c0 ds with
  | nil =>
    cases ds with
    | nil => simp [addPoly, powPolyStepAux, powPolyStepDerivYAux]
    | cons _ _ => simp at hlen
  | cons c1 cs' ih =>
    cases ds with
    | nil => simp at hlen
    | cons d1 ds' =>
      have hlen' : cs'.length = ds'.length := by simp at hlen; omega
      cases cs' with
      | nil =>
        cases ds' with
        | nil =>
          simp only [addPoly, powPolyStepAux, powPolyStepDerivYAux]
          have hs : (((i + 1 : Nat) : Rat)) = (i : Rat) + 1 := rat_natCast_succ i
          congr 1
          grind
        | cons _ _ => simp at hlen'
      | cons c2 cs'' =>
        cases ds' with
        | nil => simp at hlen'
        | cons d2 ds'' =>
          have hih := ih (i + 1) c1 (d2 :: ds'') (by simp only [List.length_cons] at hlen' ⊢; omega)
          simp only [addPoly] at hih ⊢
          simp only [powPolyStepAux, powPolyStepDerivYAux] at hih ⊢
          rw [hih]
          simp only [addPoly]
          have hs : (((i + 1 : Nat) : Rat)) = (i : Rat) + 1 := rat_natCast_succ i
          congr 1
          grind

private theorem powPolyCoeffs_succ_b (a b : Nat) (y : Rat) :
    powPolyCoeffs a (b + 1) y =
      addPoly (0 :: powPolyCoeffs a b y) (powPolyDerivYCoeffs a b y) := by
  induction a with
  | zero =>
    simp only [powPolyCoeffs, powPolyDerivYCoeffs]
    have hinit : powPolyInit (b + 1) = 0 :: powPolyInit b := by
      simp [powPolyInit, List.replicate_succ]
    rw [hinit, addPoly_zero_right]
    have hlen : (0 :: powPolyInit b).length ≥ b + 1 := by simp [powPolyInit]
    simp only [hlen, ↓reduceIte]
  | succ k ih =>
    simp only [powPolyCoeffs, powPolyDerivYCoeffs, powPolyStep]
    rw [ih]
    have hlen : (powPolyCoeffs k b y).length = (powPolyDerivYCoeffs k b y).length := by
      rw [powPolyCoeffs_length, powPolyDerivYCoeffs_length]
    rw [powPolyStepAux_shiftAdd (y - (k : Rat)) 0 0 (powPolyCoeffs k b y)
      (powPolyDerivYCoeffs k b y) hlen]
    have hhead : powPolyStepAux (y - (k : Rat)) 0 (0 :: powPolyCoeffs k b y) =
        0 :: powPolyStepAux (y - (k : Rat)) 1 (powPolyCoeffs k b y) := by
      cases hc : powPolyCoeffs k b y with
      | nil =>
        have := powPolyCoeffs_length k b y
        rw [hc] at this; simp at this
      | cons c0 cs =>
        simp [powPolyStepAux, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]
    rw [hhead]

/-- Exact algebraic laws of `_pow_poly_coeffs` evaluated with `evalpoly`:
1. Base case `A = 0` gives `L^B`.
2. `powPoly` equals `evalPoly (powPolyCoeffs a b y) L`.
3. Exact `∂₁` (`x`-derivative) differential recurrence:
   `P_{A+1,B}(y, L) = (y - A) * P_{A,B}(y, L) + ∂_L P_{A,B}(y, L)`.
4. Exact `∂₂` (`y`-derivative) differential recurrence:
   `P_{A,B+1}(y, L) = L * P_{A,B}(y, L) + ∂_y P_{A,B}(y, L)`.
5. Length is `B + 1` and the `L^B` coefficient is `fallingFactorial A y` for `A ≥ 1`. -/
def powPolyDiffRecurrence : Prop := ∀ (a b : Nat) (y L : Rat),
  evalPoly (powPolyCoeffs 0 b y) L = L ^ b ∧
  powPoly a b y L = evalPoly (powPolyCoeffs a b y) L ∧
  evalPoly (powPolyCoeffs (a + 1) b y) L =
    (y - (a : Rat)) * evalPoly (powPolyCoeffs a b y) L +
      evalPoly (polyDerivL (powPolyCoeffs a b y)) L ∧
  evalPoly (powPolyCoeffs a (b + 1) y) L =
    L * evalPoly (powPolyCoeffs a b y) L + evalPoly (powPolyDerivYCoeffs a b y) L ∧
  (powPolyCoeffs a b y).length = b + 1 ∧
  (1 ≤ a → (powPolyCoeffs a b y).getLast? = some (fallingFactorial a y))

theorem powPolyDiffRecurrence_holds : powPolyDiffRecurrence := by
  intro a b y L
  refine ⟨evalPoly_powPolyInit b L, rfl, ?_, ?_,
    powPolyCoeffs_length a b y, powPolyCoeffs_leading a b y⟩
  · simp only [powPolyCoeffs, powPolyStep]
    rw [evalPoly_powPolyStepAux]
    cases hc : powPolyCoeffs a b y with
    | nil => simp [polyDerivL, polyDerivLAux]
    | cons _ _ => rfl
  · rw [powPolyCoeffs_succ_b, evalPoly_addPoly, evalPoly_cons, Rat.add_zero, Rat.mul_comm]

example : 1 ≤ (1 : Nat) := by decide

/-- `SafeLogDerivative{N}` uses the exact `x > 0` guard of `safe_log` on `FloatOrDual`,
never calling its inner formula outside `x > 0`, returning NaN iff `x > 0` is false when
the inner formula is non-NaN on `x > 0`, and forwarding unguarded on generic operands. -/
def safeLogDerivDomain : Prop :=
  (∀ (inner : Nat → JF → Jl JF) (kind : OperandKind) (n : Nat) (x : JF),
    hasUnaryGuard kind = true →
    (greater x (.fin 0) = false → safeLogDerivFloat inner kind n x = .ok .nan) ∧
    (greater x (.fin 0) = true → safeLogDerivFloat inner kind n x = inner n x) ∧
    ((∀ z, greater z (.fin 0) = true → inner n z ≠ .ok .nan) →
      (safeLogDerivFloat inner kind n x = .ok .nan ↔ greater x (.fin 0) = false))) ∧
  (∀ (base : Unary → JF → Jl JF) (kind : OperandKind) (n : Nat) (x : JF),
    hasUnaryGuard kind = true →
    safeLogDerivFloat (fun _ z => base .log z) kind n x = safeUnary base true .log x) ∧
  (∀ (inner : Nat → JF → Jl JF) (kind : OperandKind) (n : Nat) (x : JF),
    hasUnaryGuard kind = false →
    safeLogDerivFloat inner kind n x = inner n x)

theorem safeLogDerivDomain_holds : safeLogDerivDomain := by
  refine ⟨?_, ?_, ?_⟩
  · intro inner kind n x hg
    refine ⟨?_, ?_, ?_⟩
    · intro hle
      simp [safeLogDerivFloat, hg, hle]
    · intro hgt
      simp [safeLogDerivFloat, hg, hgt]
    · intro hnonnan
      cases hgt : greater x (.fin 0)
      · simp [safeLogDerivFloat, hg, hgt]
      · simp [safeLogDerivFloat, hg, hgt, hnonnan x hgt]
  · intro base kind n x hg
    rw [safeUnary_float]
    cases hgt : greater x (.fin 0) <;> simp [safeLogDerivFloat, hg, domain, hgt]
  · intro inner kind n x hg
    simp [safeLogDerivFloat, hg]

example : hasUnaryGuard .abstractFloat = true ∧
    (∀ z, greater z (.fin 0) = true →
      (fun (_ : Nat) (_ : JF) => (Except.ok (JF.fin 1) : Jl JF)) 1 z ≠ .ok .nan) :=
  ⟨rfl, fun _ _ h => by cases h⟩
example : hasUnaryGuard .other = false := by decide

private theorem jf_finite_sub (a b : Rat) : JF.fin a - JF.fin b = .fin (a - b) := by
  change JF.fin (a + -b) = .fin (a - b)
  rw [Rat.sub_eq_add_neg]

private theorem fallingFactorialJF_fin (a : Nat) (q : Rat) :
    fallingFactorialJF a (.fin q) = .fin (fallingFactorial a q) := by
  have hloop : ∀ (k : Nat) (acc : Rat),
      fallingFactorialJFLoop (.fin q) (.fin acc) k = .fin (fallingFactorialLoop q acc k) := by
    intro k
    induction k with
    | zero => intro acc; rfl
    | succ j ih =>
      intro acc
      simp only [fallingFactorialJFLoop, fallingFactorialLoop, ih, jf_finite_sub,
        SymReg.HofMig.jf_finite_mul]
  exact hloop (a - 1) q

/-- `SafePowDerivative{A,B}` propagates NaN in either argument before touching `safe_pow`,
`pow`, or `log`. -/
def safePowDerivNaNPropagation : Prop :=
  ∀ (safePowCb powCb : JF → JF → Jl JF) (logCb : JF → Jl JF)
    (polyEval : Nat → Nat → JF → JF → Jl JF) (a b : Nat) (x y : JF),
    (x = .nan ∨ y = .nan) →
    safePowDerivFloat safePowCb powCb logCb polyEval a b x y = .ok .nan

theorem safePowDerivNaNPropagation_holds : safePowDerivNaNPropagation := by
  intro safePowCb powCb logCb polyEval a b x y h
  rcases h with rfl | rfl
  · simp [safePowDerivFloat, isNaN, pure, Except.pure]
  · cases x <;> simp [safePowDerivFloat, isNaN, pure, Except.pure]

example : JF.nan = .nan ∨ JF.fin 0 = .nan := Or.inl rfl

/-- Negative-base safety (#810): for `B ≥ 1` and `x < 0` (including integer exponents `y`),
`SafePowDerivative{A,B}` always returns `.ok .nan` and never invokes `log(x)`. -/
def safePowDerivNegativeBase : Prop :=
  ∀ (safePowCb powCb : JF → JF → Jl JF) (logCb : JF → Jl JF)
    (polyEval : Nat → Nat → JF → JF → Jl JF) (a b : Nat) (x y : JF),
    1 ≤ b → less x (.fin 0) = true →
    safePowDerivFloat safePowCb powCb logCb polyEval a b x y = .ok .nan

theorem safePowDerivNegativeBase_holds : safePowDerivNegativeBase := by
  intro safePowCb powCb logCb polyEval a b x y hb hneg
  have hb0 : (b == 0) = false := by
    cases b with
    | zero => omega
    | succ _ => rfl
  cases x with
  | nan => simp [less, greater] at hneg
  | posInf => simp [less, greater] at hneg
  | negInf =>
    cases y <;>
      simp [safePowDerivFloat, isNaN, hb0, greater, SymReg.MutateGen.isZero, pure, Except.pure]
  | fin q =>
    have hq : q < 0 := by simpa [less, greater] using hneg
    have hgt : greater (.fin q) (.fin 0) = false := by
      simp only [greater, decide_eq_false_iff_not]
      grind
    have hnz : SymReg.MutateGen.isZero (.fin q) = false := by
      simp only [SymReg.MutateGen.isZero, beq_eq_false_iff_ne]
      grind
    cases y <;>
      simp [safePowDerivFloat, isNaN, hb0, hgt, hnz, pure, Except.pure]

example : 1 ≤ (1 : Nat) ∧ less (.fin (-2)) (.fin 0) = true := by decide

/-- Zero-base boundary: for `B ≥ 1` and `isZero x`, `SafePowDerivative{A,B}` returns
`.ok (.fin 0)` iff `y > A` and `.ok .nan` otherwise, never invoking `log(0)`. -/
def safePowDerivZeroBase : Prop :=
  ∀ (safePowCb powCb : JF → JF → Jl JF) (logCb : JF → Jl JF)
    (polyEval : Nat → Nat → JF → JF → Jl JF) (a b : Nat) (x y : JF),
    1 ≤ b → SymReg.MutateGen.isZero x = true →
    (safePowDerivFloat safePowCb powCb logCb polyEval a b x y = .ok (.fin 0) ↔
      greater y (.fin (a : Rat)) = true) ∧
    (safePowDerivFloat safePowCb powCb logCb polyEval a b x y = .ok .nan ↔
      greater y (.fin (a : Rat)) = false)

theorem safePowDerivZeroBase_holds : safePowDerivZeroBase := by
  intro safePowCb powCb logCb polyEval a b x y hb hxz
  have hx : x = .fin 0 := by
    cases x with
    | fin q =>
      simp only [SymReg.MutateGen.isZero, beq_iff_eq] at hxz
      subst hxz; rfl
    | nan | posInf | negInf => simp [SymReg.MutateGen.isZero] at hxz
  subst hx
  have hb0 : (b == 0) = false := by
    cases b with
    | zero => omega
    | succ _ => rfl
  have hgt0 : greater (.fin 0) (.fin 0) = false := by decide
  cases y with
  | nan =>
    simp [safePowDerivFloat, isNaN, greater, pure, Except.pure]
  | posInf =>
    simp [safePowDerivFloat, isNaN, hb0, SymReg.MutateGen.isZero, greater, pure, Except.pure]
  | negInf =>
    simp [safePowDerivFloat, isNaN, hb0, SymReg.MutateGen.isZero, greater, pure, Except.pure]
  | fin q =>
    cases hgy : greater (.fin q) (.fin (a : Rat)) <;>
      simp [safePowDerivFloat, isNaN, hb0, hgt0, SymReg.MutateGen.isZero, hgy, pure, Except.pure]

example : 1 ≤ (1 : Nat) ∧ SymReg.MutateGen.isZero (.fin 0) = true := by decide

/-- Zero-polynomial short-circuit (exact-finite `JF` arithmetic): for `B = 0`, any non-NaN `x`
(including `x = 0`), and any natural exponent `y = m < A`, the guarded `SafePowDerivative{A,0}`
specialization short-circuits to `.ok (.fin 0)` before invoking `safe_pow(x, y - A)`, preventing
`0 * NaN`. Under IEEE-754 binary64, this requires the prefix products not to overflow before the
zero factor (e.g., `m = 171, A = 172` overflows `171!`). -/
def safePowDerivZeroPolyShortCircuit : Prop :=
  ∀ (safePowCb powCb : JF → JF → Jl JF) (logCb : JF → Jl JF)
    (polyEval : Nat → Nat → JF → JF → Jl JF) (a m : Nat) (x : JF),
    x ≠ .nan → m < a →
    safePowDerivFloat safePowCb powCb logCb polyEval a 0 x (.fin (m : Rat)) = .ok (.fin 0)

theorem safePowDerivZeroPolyShortCircuit_holds : safePowDerivZeroPolyShortCircuit := by
  intro safePowCb powCb logCb polyEval a m x hne hlt
  have hxnan : isNaN x = false := by
    cases x with
    | nan => exact absurd rfl hne
    | fin _ | posInf | negInf => rfl
  have hff : fallingFactorialJF a (.fin (m : Rat)) = .fin 0 := by
    rw [fallingFactorialJF_fin, fallingFactorialRootsAndPowPolyBase_holds.1 a m hlt]
  simp [safePowDerivFloat, isNaN, hff, SymReg.MutateGen.isZero, pure, Except.pure]

example : JF.fin 0 ≠ .nan ∧ (0 : Nat) < 1 := ⟨by decide, by decide⟩

private theorem repeatStr_toList (s : String) (n : Nat) :
    (repeatStr s n).toList = (List.replicate n s.toList).flatten := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [repeatStr, String.toList_append, ih, List.replicate_succ]

private theorem replicate_singleton_flatten (c : Char) (n : Nat) :
    (List.replicate n [c]).flatten = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

/-- Reachable operator predicate: base `safe_log`/`safe_pow`, `SafeLogDerivative{N}` with `N ≥ 1`,
and `SafePowDerivative{A,B}` with `A + B ≥ 1`. -/
def isReachableDerivOp : DerivOp → Prop
  | .safeLog | .safePow => True
  | .safeLogDeriv n => 1 ≤ n
  | .safePowDeriv a b => 1 ≤ a + b

private theorem count_char_replicate_pair (c₁ c₂ target : Char) (n : Nat) :
    ((List.replicate n [c₁, c₂]).flatten).count target =
      n * ((if c₁ == target then 1 else 0) + (if c₂ == target then 1 else 0)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append,
      List.count_cons, ih, Nat.succ_mul]
    omega

/-- Printing laws (`src/Operators.jl:194-195,204-207`): `SafeLogDerivative{N}` prints `N` copies
of `∂` followed by `log`; `SafePowDerivative{A,B}` prints `A` copies of `∂₁` followed by `B`
copies of `∂₂` followed by `[^]`; and `derivPrintedName` is injective on all reachable operators. -/
def derivPrinting : Prop :=
  (∀ n : Nat,
    (derivPrintedName (.safeLogDeriv n)).toList = List.replicate n '∂' ++ ['l', 'o', 'g']) ∧
  (∀ a b : Nat,
    (derivPrintedName (.safePowDeriv a b)).toList =
      (List.replicate a ['∂', '₁']).flatten ++
      (List.replicate b ['∂', '₂']).flatten ++ ['[', '^', ']']) ∧
  (∀ op₁ op₂ : DerivOp,
    isReachableDerivOp op₁ → isReachableDerivOp op₂ →
    derivPrintedName op₁ = derivPrintedName op₂ → op₁ = op₂)

theorem derivPrinting_holds : derivPrinting := by
  have hlogList : ∀ n : Nat,
      (derivPrintedName (.safeLogDeriv n)).toList = List.replicate n '∂' ++ ['l', 'o', 'g'] := by
    intro n
    simp only [derivPrintedName, String.toList_append, repeatStr_toList]
    have hd : ("∂").toList = ['∂'] := by decide
    have hlog : ("log").toList = ['l', 'o', 'g'] := by decide
    rw [hd, hlog, replicate_singleton_flatten]
  have hpowList : ∀ a b : Nat,
      (derivPrintedName (.safePowDeriv a b)).toList =
        (List.replicate a ['∂', '₁']).flatten ++
        (List.replicate b ['∂', '₂']).flatten ++ ['[', '^', ']'] := by
    intro a b
    simp only [derivPrintedName, String.toList_append, repeatStr_toList]
    have h1 : ("∂₁").toList = ['∂', '₁'] := by decide
    have h2 : ("∂₂").toList = ['∂', '₂'] := by decide
    have hp : ("[^]").toList = ['[', '^', ']'] := by decide
    rw [h1, h2, hp]
  refine ⟨hlogList, hpowList, ?_⟩
  · intro op₁ op₂ hr₁ hr₂ heq
    have hlist : (derivPrintedName op₁).toList = (derivPrintedName op₂).toList := by
      rw [heq]
    cases op₁ <;> cases op₂
    · rfl
    · exfalso; exact absurd heq (by decide)
    · rename_i n
      simp only [isReachableDerivOp] at hr₂
      have hc := congrArg (fun l => l.count '∂') hlist
      rw [hlogList n] at hc
      simp [derivPrintedName, List.count_append] at hc
      omega
    · rename_i a b
      have hc := congrArg (fun l => l.count '[') hlist
      rw [hpowList a b] at hc
      simp [derivPrintedName, List.count_append, count_char_replicate_pair] at hc
    · exfalso; exact absurd heq (by decide)
    · rfl
    · rename_i n
      have hc := congrArg (fun l => l.count 'l') hlist
      rw [hlogList n] at hc
      simp [derivPrintedName, List.count_append, List.count_replicate] at hc
    · rename_i a b
      have hc := congrArg (fun l => l.count '[') hlist
      rw [hpowList a b] at hc
      simp [derivPrintedName, List.count_append, count_char_replicate_pair] at hc
    · rename_i n
      simp only [isReachableDerivOp] at hr₁
      have hc := congrArg (fun l => l.count '∂') hlist
      rw [hlogList n] at hc
      simp [derivPrintedName, List.count_append] at hc
      omega
    · rename_i n
      have hc := congrArg (fun l => l.count 'l') hlist
      rw [hlogList n] at hc
      simp [derivPrintedName, List.count_append, List.count_replicate] at hc
    · rename_i n₁ n₂
      have hc := congrArg (fun l => l.count '∂') hlist
      rw [hlogList n₁, hlogList n₂] at hc
      simp [List.count_append] at hc
      exact congrArg DerivOp.safeLogDeriv hc
    · rename_i n a b
      have hc := congrArg (fun l => l.count '[') hlist
      rw [hlogList n, hpowList a b] at hc
      simp [List.count_append, List.count_replicate, count_char_replicate_pair] at hc
    · rename_i a b
      have hc := congrArg (fun l => l.count '[') hlist
      rw [hpowList a b] at hc
      simp [derivPrintedName, List.count_append, count_char_replicate_pair] at hc
    · rename_i a b
      have hc := congrArg (fun l => l.count '[') hlist
      rw [hpowList a b] at hc
      simp [derivPrintedName, List.count_append, count_char_replicate_pair] at hc
    · rename_i a b n
      have hc := congrArg (fun l => l.count '[') hlist
      rw [hpowList a b, hlogList n] at hc
      simp [List.count_append, List.count_replicate, count_char_replicate_pair] at hc
    · rename_i a₁ b₁ a₂ b₂
      have hc1 := congrArg (fun l => l.count '₁') hlist
      have hc2 := congrArg (fun l => l.count '₂') hlist
      rw [hpowList a₁ b₁, hpowList a₂ b₂] at hc1 hc2
      simp [List.count_append, count_char_replicate_pair] at hc1 hc2
      rw [hc1, hc2]

example : isReachableDerivOp (.safeLogDeriv 1) ∧ isReachableDerivOp (.safePowDeriv 1 0) :=
  ⟨Nat.le_refl 1, Nat.le_refl 1⟩
end SymReg.Operators
