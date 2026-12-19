import SymReg.Options.Core
import SymReg.HofMig.Core
import SymReg.MutateGen.Sample

/-!
Scalar operators in `src/Operators.jl`. Scalars reuse DE's exact-finite JF model,
including its exclusion of rounding, overflow and signed zero. External numerical
functions are arbitrary exception-valued callbacks. Source guards give the same
decisions for positive and negative zero; sign-dependent base results are outside
JF's scope. Dual derivatives and quantity dimensions are external callback behavior;
the scalar dispatch and guards are modelled here.
-/
namespace SymReg.Operators
open DynExpr
open DynExpr.Expressions.Sampling (greater)
open SymReg.HofMig (less greaterEqual)

/-- Nine guarded unary methods, `src/Operators.jl:50-76`. -/
inductive Unary where
  | log | log2 | log10 | log1p | asin | acos | acosh | atanh | sqrt
  deriving DecidableEq, Repr

/-- Domain tests copied from `src/Operators.jl:50-76`, with unordered NaN comparisons. -/
def domain : Unary → JF → Bool
  | .log, x | .log2, x | .log10, x => greater x (.fin 0)
  | .log1p, x => greater x (.fin (-1))
  | .asin, x | .acos, x | .atanh, x =>
      greaterEqual x (.fin (-1)) && greaterEqual (.fin 1) x
  | .acosh, x => greaterEqual x (.fin 1)
  | .sqrt, x => greaterEqual x (.fin 0)



/-- Runtime `isinteger` for JF; infinities and NaN are not integers. The rational
representation is reduced, so denominator one characterizes integer values. -/
def isInteger : JF → Bool
  | .fin q => q.den == 1
  | _ => false

inductive OperandKind where
  | abstractFloat | dual | quantity | other
  deriving DecidableEq

def hasUnaryGuard : OperandKind → Bool
  | .abstractFloat | .dual => true
  | _ => false

structure UnaryRuntime (A B R : Type) where
  kind : OperandKind
  greaterZero : A → Jl Bool
  greaterNegUnit : A → Jl Bool
  atLeastNegUnit : A → Jl Bool
  atMostUnit : A → Jl Bool
  atLeastUnit : A → Jl Bool
  atLeastZero : A → Jl Bool
  typedNaN : Unit → Jl R
  convert : B → Jl R
  checkedBase : Unary → A → Jl B
  genericBase : Unary → A → Jl R

-- Source: src/Operators.jl:50-76,88-96
-- return x > zero(x) ? log(x) : T(NaN)
-- return x > zero(x) ? log2(x) : T(NaN)
-- return x > zero(x) ? log10(x) : T(NaN)
-- return x > -oneunit(x) ? log1p(x) : T(NaN)
-- return -oneunit(x) <= x <= oneunit(x) ? asin(x) : T(NaN)
-- return -oneunit(x) <= x <= oneunit(x) ? acos(x) : T(NaN)
-- return x >= oneunit(x) ? acosh(x) : T(NaN)
-- return -oneunit(x) <= x <= oneunit(x) ? atanh(x) : T(NaN)
-- return x >= zero(x) ? sqrt(x) : T(NaN)
def safeUnaryTyped {A B R : Type} (rt : UnaryRuntime A B R) (op : Unary) (x : A) : Jl R := do
  if !hasUnaryGuard rt.kind then return ← rt.genericBase op x
  let accepted ← match op with
    | .log | .log2 | .log10 => rt.greaterZero x
    | .log1p => rt.greaterNegUnit x
    | .asin | .acos | .atanh =>
      if ← rt.atLeastNegUnit x then rt.atMostUnit x else pure false
    | .acosh => rt.atLeastUnit x
    | .sqrt => rt.atLeastZero x
  if accepted then rt.convert (← rt.checkedBase op x) else rt.typedNaN ()

def safeUnary (base : Unary → JF → Jl JF) (specialized : Bool) (op : Unary) (x : JF) : Jl JF :=
  safeUnaryTyped
    { kind := if specialized then .abstractFloat else .other
      greaterZero := fun v => .ok (greater v (.fin 0))
      greaterNegUnit := fun v => .ok (greater v (.fin (-1)))
      atLeastNegUnit := fun v => .ok (greaterEqual v (.fin (-1)))
      atMostUnit := fun v => .ok (greaterEqual (.fin 1) v)
      atLeastUnit := fun v => .ok (greaterEqual v (.fin 1))
      atLeastZero := fun v => .ok (greaterEqual v (.fin 0))
      typedNaN := fun _ => .ok .nan, convert := Except.ok
      checkedBase := base, genericBase := base } op x

theorem safeUnary_float (base : Unary → JF → Jl JF) (op : Unary) (x : JF) :
    safeUnary base true op x = (if domain op x then base op x else .ok .nan) := by
  unfold safeUnary safeUnaryTyped domain
  cases hb : base op x <;> cases op <;>
    simp [hasUnaryGuard, Bind.bind, Except.bind, Pure.pure, Except.pure, hb] <;>
    split <;> simp_all

def hasPowerGuard : OperandKind → Bool
  | .abstractFloat | .dual | .quantity => true
  | .other => false

structure PowerRuntime (A B P R : Type) where
  baseKind : OperandKind
  exponentKind : OperandKind
  promoteType : Unit → Jl P
  isInteger : B → Jl Bool
  negativeExponent : B → Jl Bool
  positiveExponent : B → Jl Bool
  zeroBase : A → Jl Bool
  negativeBase : A → Jl Bool
  nonpositiveBase : A → Jl Bool
  typedNaN : P → Jl R
  base : A → B → Jl R

-- Source: src/Operators.jl:35-49,87
-- function safe_pow(
--     x::T1, y::T2
-- ) where {
--     T1<:Union{FloatOrDual,UnionAbstractQuantity},
--     T2<:Union{FloatOrDual,UnionAbstractQuantity},
-- }
--     T = promote_type(T1, T2)
--     if isinteger(y)
--         y < zero(y) && iszero(x) && return T(NaN)
--     else
--         y > zero(y) && x < zero(x) && return T(NaN)
--         y < zero(y) && x <= zero(x) && return T(NaN)
--     end
--     return x^y
-- end
-- safe_pow(x, y) = x^y
def safePowTyped {A B P R : Type} (rt : PowerRuntime A B P R) (x : A) (y : B) : Jl R := do
  if hasPowerGuard rt.baseKind && hasPowerGuard rt.exponentKind then
    let t ← rt.promoteType ()
    if ← rt.isInteger y then
      if ← rt.negativeExponent y then
        if ← rt.zeroBase x then return ← rt.typedNaN t
    else
      if ← rt.positiveExponent y then
        if ← rt.negativeBase x then return ← rt.typedNaN t
      if ← rt.negativeExponent y then
        if ← rt.nonpositiveBase x then return ← rt.typedNaN t
  rt.base x y

/-- The exact two branches in `src/Operators.jl:42-47`. Quantities use this same
method; their comparison, conversion and power operations remain external services. -/
def rejectsPower (x y : JF) : Bool :=
  if isInteger y then less y (.fin 0) && SymReg.MutateGen.isZero x
  else (greater y (.fin 0) && less x (.fin 0)) ||
       (less y (.fin 0) && greaterEqual (.fin 0) x)

/-- The standard Float specialization uses JF's IEEE predicates. -/
def safePow (base : JF → JF → Jl JF) (promotedNaN : Jl JF)
    (specialized : Bool) (x y : JF) : Jl JF :=
  let kind := if specialized then OperandKind.abstractFloat else OperandKind.other
  safePowTyped
    { baseKind := kind, exponentKind := kind, promoteType := fun _ => .ok ()
      isInteger := fun v => .ok (isInteger v)
      negativeExponent := fun v => .ok (less v (.fin 0))
      positiveExponent := fun v => .ok (greater v (.fin 0))
      zeroBase := fun v => .ok (SymReg.MutateGen.isZero v)
      negativeBase := fun v => .ok (less v (.fin 0))
      nonpositiveBase := fun v => .ok (greaterEqual (.fin 0) v)
      typedNaN := fun _ => promotedNaN, base } x y

theorem safePow_float (base : JF → JF → Jl JF) (nan : Jl JF) (x y : JF) :
    safePow base nan true x y = (if rejectsPower x y then nan else base x y) := by
  unfold safePow safePowTyped rejectsPower
  simp only [hasPowerGuard, Bool.true_and, ite_true, Bind.bind, Except.bind]
  cases isInteger y <;> cases less y (.fin 0) <;> cases greater y (.fin 0) <;>
    cases SymReg.MutateGen.isZero x <;> cases less x (.fin 0) <;>
    cases greaterEqual (.fin 0) x <;> cases nan <;> rfl

/-- Julia Bool-times-float multiplication has a strong zero:
`false * NaN == 0.0`. This is distinct from JF's float-times-float multiplication. -/
def boolMul (b : Bool) (x : JF) : JF := if b then x else .fin 0

/-- Algebraic wrappers `src/Operators.jl:81-85,98-100`. -/
def square (x : JF) := x * x
def cube (x : JF) := (x * x) * x
def plus (x y : JF) := x + y
def sub (x y : JF) := x - y
def mult (x y : JF) := x * y
def neg (x : JF) := -x

/-- Comparison/logic wrappers `src/Operators.jl:101-124`; one(x) is the
scalar unit one, including for NaN/Inf. -/
def greaterOp (x y : JF) := boolMul (greater x y) (.fin 1)
def lessOp (x y : JF) := boolMul (less x y) (.fin 1)
def greaterEqualOp (x y : JF) := boolMul (greaterEqual x y) (.fin 1)
def lessEqualOp (x y : JF) := boolMul (greaterEqual y x) (.fin 1)
def cond (x y : JF) := boolMul (greater x (.fin 0)) y
def relu (x : JF) := boolMul (greater x (.fin 0)) x
-- Source: src/Operators.jl:119-124
-- function logical_or(x, y)
--     return ((x > zero(x)) | (y > zero(y))) * one(x)
-- end
-- function logical_and(x, y)
--     return ((x > zero(x)) & (y > zero(y))) * one(x)
-- end
def logicalBinary {A : Type} (compare : A → Jl Bool) (one : A → Jl A)
    (scale : Bool → A → Jl A) (conjunction : Bool) (x y : A) : Jl A := do
  let a ← compare x
  let b ← compare y
  let unit ← one x
  scale (if conjunction then a && b else a || b) unit

-- Source: src/Operators.jl:14-17
-- function gamma(x::T)::T where {T<:Number}
--     out = SpecialFunctions.gamma(x)
--     return isinf(out) ? T(NaN) : out
-- end
def gamma {A B : Type} (base : A → Jl B) (infinite : B → Jl Bool)
    (nan : Unit → Jl A) (convert : B → Jl A) (x : A) : Jl A := do
  let out ← base x
  if ← infinite out then nan () else convert out

/-- `atanh_clip`, `src/Operators.jl:19`: external Base mod/atanh calls may throw.
The source comment uses `%`, while execution uses mod. -/
def atanhClip (modulo : JF → JF → Jl JF) (atanh : JF → Jl JF) (x : JF) : Jl JF := do
  let wrapped ← modulo (x + .fin 1) (.fin 1 + .fin 1)
  let out ← atanh (wrapped - .fin 1)
  return out * .fin 1

-- Source: src/Operators.jl:163-168; Julia base/deprecated.jl
-- @deprecate pow(x, y) safe_pow(x, y)
-- @deprecate pow_abs(x, y) safe_pow(x, y)
-- @ignore pow(x, y) = safe_pow(x, y)
-- @ignore pow_abs(x, y) = safe_pow(x, y)
def pow {A B P R : Type} (depwarn : String → Jl Unit) (rt : PowerRuntime A B P R)
    (x : A) (y : B) : Jl R := do
  depwarn "pow"
  safePowTyped rt x y
def powAbs {A B P R : Type} (depwarn : String → Jl Unit) (rt : PowerRuntime A B P R)
    (x : A) (y : B) : Jl R := do
  depwarn "pow_abs"
  safePowTyped rt x y

/-- `get_safe_op`, `src/Operators.jl:171-185`, reusing Options' existing function
identities and normalization. Unlike Options.opmap it does not map plus/mult/sub/div/pow. -/
def getSafeOp (op : Nat) : Nat :=
  if op = 5 ∨ (7 ≤ op ∧ op ≤ 19) then SymReg.Options.opmap op else op

/-- Safe function identity for each unary method, `src/Operators.jl:173-181`. -/
def safeId : Unary → Nat
  | .log => 110 | .log10 => 111 | .log2 => 112 | .log1p => 113
  | .sqrt => 114 | .asin => 115 | .acos => 116 | .acosh => 117 | .atanh => 118

/-- Base names are separate from the printed override table, `src/Operators.jl:128-137`. -/
def unaryName : Unary → String
  | .log => "log" | .log2 => "log2" | .log10 => "log10" | .log1p => "log1p"
  | .asin => "asin" | .acos => "acos" | .acosh => "acosh" | .atanh => "atanh" | .sqrt => "sqrt"

def printedName : Nat → Option String
  | 105 => some "^" | 110 => some "log" | 111 => some "log10" | 112 => some "log2"
  | 113 => some "log1p" | 114 => some "sqrt" | 115 => some "asin" | 116 => some "acos"
  | 117 => some "acosh" | 118 => some "atanh" | _ => none

/-- Pretty-only comparison names, `src/Operators.jl:141-144`. -/
def prettyName : Nat → Option String
  | 106 => some ">" | 107 => some "<" | 108 => some ">=" | 109 => some "<=" | _ => none

/-- Explicit aliases by arity, `src/Operators.jl:147-160`. An absent override leaves
DE's generic alias behavior outside this table. -/
def operatorAlias (op arity : Nat) : Option Nat :=
  match arity with
  | 1 => if 110 ≤ op ∧ op ≤ 118 then some (op - 99) else none
  | 2 => if 105 ≤ op ∧ op ≤ 109 then some (if op = 105 then 5 else op - 99) else none
  | _ => none


/-- Derivative operator AST, `src/Operators.jl:100-101,157-164`. -/
inductive DerivOp where
  | safeLog
  | safePow
  | safeLogDeriv (n : Nat)
  | safePowDeriv (a b : Nat)
  deriving DecidableEq, Repr

-- Source: src/Operators.jl:157-164
-- DD.operator_derivative(::typeof(safe_log), ::Val{1}, ::Val{1}) = SafeLogDerivative{1}()
-- DD.operator_derivative(::SafeLogDerivative{N}, ::Val{1}, ::Val{1}) = SafeLogDerivative{N + 1}()
-- DD.operator_derivative(::typeof(safe_pow), ::Val{2}, ::Val{1}) = SafePowDerivative{1,0}()
-- DD.operator_derivative(::typeof(safe_pow), ::Val{2}, ::Val{2}) = SafePowDerivative{0,1}()
-- DD.operator_derivative(::SafePowDerivative{A,B}, ::Val{2}, ::Val{1}) = SafePowDerivative{A + 1,B}()
-- DD.operator_derivative(::SafePowDerivative{A,B}, ::Val{2}, ::Val{2}) = SafePowDerivative{A,B + 1}()
-- `none` means no SymbolicRegression specialization (Julia falls back to `DynamicDiff.OperatorDerivative`).
def operatorDerivative : DerivOp → Nat → Nat → Option DerivOp
  | .safeLog, 1, 1 => some (.safeLogDeriv 1)
  | .safeLogDeriv n, 1, 1 => some (.safeLogDeriv (n + 1))
  | .safePow, 2, 1 => some (.safePowDeriv 1 0)
  | .safePow, 2, 2 => some (.safePowDeriv 0 1)
  | .safePowDeriv a b, 2, 1 => some (.safePowDeriv (a + 1) b)
  | .safePowDeriv a b, 2, 2 => some (.safePowDeriv a (b + 1))
  | _, _, _ => none

/-- Iterated `operatorDerivative` along a sequence of argument indices. -/
def derivSteps (arity : Nat) : List Nat → DerivOp → Option DerivOp
  | [], op => some op
  | arg :: args, op =>
    match operatorDerivative op arity arg with
    | some next => derivSteps arity args next
    | none => none

-- Source: src/Operators.jl:103-106
-- _signed_factorial(prototype, ::Val{K}): sign = iseven(K) ? one(prototype) : -one(prototype); prod(1:K; init=sign)
-- Called as _signed_factorial(x, Val(N - 1)) in SafeLogDerivative{N}.
def logDerivCoeffLoop (c : Rat) : Nat → Rat
  | 0 => c
  | k + 1 => logDerivCoeffLoop c k * ((k + 1 : Nat) : Rat)

def logDerivCoeff (n : Nat) : Rat :=
  let c : Rat := if n % 2 == 1 then 1 else -1
  logDerivCoeffLoop c (n - 1)

-- Source: src/Operators.jl:108-110
-- _falling_factorial(y, ::Val{A}): prod(ntuple(k -> y - (k - 1), Val(A)))
def fallingFactorialLoop (y acc : Rat) : Nat → Rat
  | 0 => acc
  | k + 1 => fallingFactorialLoop y acc k * (y - ((k + 1 : Nat) : Rat))

def fallingFactorial (a : Nat) (y : Rat) : Rat :=
  fallingFactorialLoop y y (a - 1)

-- Source: src/Operators.jl:112-114
-- `_pow_poly_step(c::NTuple{M}, yk)` with 1-based index `i`.
def powPolyStepAux (yk : Rat) (i : Nat) : List Rat → List Rat
  | [] => []
  | [cLast] => [yk * cLast]
  | cI :: cNext :: rest =>
    (yk * cI + (i : Rat) * cNext) :: powPolyStepAux yk (i + 1) (cNext :: rest)

def powPolyStep (yk : Rat) (c : List Rat) : List Rat :=
  powPolyStepAux yk 1 c

/-- Initial vector in `_pow_poly_coeffs`, `src/Operators.jl:117`. -/
def powPolyInit (b : Nat) : List Rat :=
  List.replicate b 0 ++ [1]

/-- `_pow_poly_coeffs(y, ::Val{A}, ::Val{B})`, `src/Operators.jl:116-122`. -/
def powPolyCoeffs (a b : Nat) (y : Rat) : List Rat :=
  match a with
  | 0 => powPolyInit b
  | a' + 1 => powPolyStep (y - (a' : Rat)) (powPolyCoeffs a' b y)

/-- Horner evaluation mirroring `Base.evalpoly(L, coeffs)` on ascending-degree coefficients,
`src/Operators.jl:141,153`. -/
def evalPoly : List Rat → Rat → Rat
  | [], _ => 0
  | [c], _ => c
  | c :: cs, L => evalPoly cs L * L + c

/-- Polynomial factor `evalpoly(L, _pow_poly_coeffs(y, Val(A), Val(B)))`,
`src/Operators.jl:140-141,152-153`, over exact rationals. -/
def powPoly (a b : Nat) (y L : Rat) : Rat :=
  evalPoly (powPolyCoeffs a b y) L

/-- Formal derivative with respect to `L` of an ascending-degree coefficient list. -/
def polyDerivLAux (i : Nat) : List Rat → List Rat
  | [] => []
  | c :: rest => ((i : Rat) * c) :: polyDerivLAux (i + 1) rest

def polyDerivL : List Rat → List Rat
  | [] => []
  | _ :: rest => polyDerivLAux 1 rest

/-- Coefficientwise sum of two ascending-degree polynomials. -/
def addPoly : List Rat → List Rat → List Rat
  | [], ds => ds
  | cs, [] => cs
  | c :: cs, d :: ds => (c + d) :: addPoly cs ds

/-- Formal derivative with respect to `y` of one `powPolyStep` iteration. -/
def powPolyStepDerivYAux (yk : Rat) (i : Nat) : List Rat → List Rat → List Rat
  | [], _ => []
  | [cLast], [dLast] => [cLast + yk * dLast]
  | cI :: cNext :: crest, dI :: dNext :: drest =>
    (cI + yk * dI + (i : Rat) * dNext) ::
      powPolyStepDerivYAux yk (i + 1) (cNext :: crest) (dNext :: drest)
  | _, _ => []

/-- Formal `y`-derivative of `powPolyCoeffs a b y`, holding `L` fixed. -/
def powPolyDerivYCoeffs (a b : Nat) (y : Rat) : List Rat :=
  match a with
  | 0 => List.replicate (b + 1) 0
  | a' + 1 =>
    powPolyStepDerivYAux (y - (a' : Rat)) 1
      (powPolyCoeffs a' b y) (powPolyDerivYCoeffs a' b y)

/-- `isnan` on `JF`. -/
def isNaN : JF → Bool
  | .nan => true
  | _ => false

/-- `_falling_factorial(y, ::Val{A})`, `src/Operators.jl:108-110`, on exact-finite `JF` scalars. -/
def fallingFactorialJFLoop (y acc : JF) : Nat → JF
  | 0 => acc
  | k + 1 => fallingFactorialJFLoop y acc k * (y - .fin ((k + 1 : Nat) : Rat))

def fallingFactorialJF (a : Nat) (y : JF) : JF :=
  fallingFactorialJFLoop y y (a - 1)

-- Source: src/Operators.jl:140-141,148-155
-- if B == 0; return _falling_factorial(y, Val(A)) * x^(y - A); end
-- coeffs = _pow_poly_coeffs(y, Val(A), Val(B)); return x^(y - A) * evalpoly(log(x), coeffs)
def powDerivUncheckedJF (powCb : JF → JF → Jl JF) (logCb : JF → Jl JF)
    (polyEval : Nat → Nat → JF → JF → Jl JF) (a b : Nat) (x y : JF) : Jl JF := do
  if b == 0 then
    let pv ← powCb x (y - .fin (a : Rat))
    pure (fallingFactorialJF a y * pv)
  else
    let base ← powCb x (y - .fin (a : Rat))
    let lx ← logCb x
    let poly ← polyEval a b y lx
    pure (base * poly)

-- Source: src/Operators.jl:124-130
-- function (::SafeLogDerivative{N})(x::T)::T where {N,T<:FloatOrDual}
--     !(x > zero(x)) && return T(NaN)
--     return _signed_factorial(x, Val(N - 1)) / x^N
-- end
-- function (::SafeLogDerivative{N})(x) where {N}
--     return _signed_factorial(x, Val(N - 1)) / x^N
-- end
def safeLogDerivFloat (inner : Nat → JF → Jl JF) (kind : OperandKind)
    (n : Nat) (x : JF) : Jl JF :=
  if hasUnaryGuard kind then
    if greater x (.fin 0) then inner n x else .ok .nan
  else
    inner n x

-- Source: src/Operators.jl:132-147 (guarded `SafePowArg` specialization)
-- (isnan(x) || isnan(y)) && return T(NaN)
-- if B == 0
--     p = _falling_factorial(y, Val(A))
--     iszero(p) && return T(0)
--     return convert(T, p * safe_pow(x, y - A))
-- elseif x > zero(x)
--     coeffs = _pow_poly_coeffs(y, Val(A), Val(B))
--     return convert(T, x^(y - A) * evalpoly(log(x), coeffs))
-- elseif iszero(x) && y > A
--     return T(0)
-- else
--     return T(NaN)
-- end
def safePowDerivFloat (safePowCb : JF → JF → Jl JF)
    (powCb : JF → JF → Jl JF) (logCb : JF → Jl JF)
    (polyEval : Nat → Nat → JF → JF → Jl JF)
    (a b : Nat) (x y : JF) : Jl JF := do
  if isNaN x || isNaN y then return .nan
  if b == 0 then
    let p := fallingFactorialJF a y
    if SymReg.MutateGen.isZero p then return .fin 0
    let pw ← safePowCb x (y - .fin (a : Rat))
    return p * pw
  else if greater x (.fin 0) then
    powDerivUncheckedJF powCb logCb polyEval a b x y
  else if SymReg.MutateGen.isZero x && greater y (.fin (a : Rat)) then
    return .fin 0
  else
    return .nan

/-- Repeated string concatenation mirroring Julia `Base.repeat(s, n)`. -/
def repeatStr (s : String) : Nat → String
  | 0 => ""
  | n + 1 => s ++ repeatStr s n

/-- `DE.get_op_name` for `safe_log`, `safe_pow`, and their derivatives,
`src/Operators.jl:197-198,207-208`. -/
def derivPrintedName : DerivOp → String
  | .safeLog => "log"
  | .safePow => "^"
  | .safeLogDeriv n => repeatStr "∂" n ++ "log"
  | .safePowDeriv a b => repeatStr "∂₁" a ++ repeatStr "∂₂" b ++ "[^]"
end SymReg.Operators
