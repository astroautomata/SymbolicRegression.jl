module OperatorsModule

using DynamicExpressions: DynamicExpressions as DE
using SpecialFunctions: SpecialFunctions
using DynamicQuantities: UnionAbstractQuantity
using SpecialFunctions: erf, erfc
using Base: @deprecate
using DynamicDiff: DynamicDiff, ForwardDiff
using ..ProgramConstantsModule: DATA_TYPE
using ...UtilsModule: @ignore
#TODO - actually add these operators to the module!

# TODO: Should this be limited to AbstractFloat instead?
function gamma(x::T)::T where {T<:Number}
    out = SpecialFunctions.gamma(x)
    return isinf(out) ? T(NaN) : out
end

atanh_clip(x) = atanh(mod(x + oneunit(x), oneunit(x) + oneunit(x)) - oneunit(x)) * one(x)
# == atanh((x + 1) % 2 - 1)

const Dual = ForwardDiff.Dual

# Implicitly defined:
#binary: mod
#unary: exp, abs, log1p, sin, cos, tan, sinh, cosh, tanh, asin, acos, atan, asinh, acosh, atanh, erf, erfc, gamma, relu, round, floor, ceil, round, sign.

const FloatOrDual = Union{AbstractFloat,Dual}
# Note that a complex dual is Complex{<:Dual}, so we are safe to use this signature.

# Use some fast operators from https://github.com/JuliaLang/julia/blob/81597635c4ad1e8c2e1c5753fda4ec0e7397543f/base/fastmath.jl
# Define allowed operators. Any julia operator can also be used.
# TODO: Add all of these operators to the precompilation.
# TODO: Since simplification is done in DynamicExpressions.jl, are these names correct anymore?
function safe_pow(
    x::T1, y::T2
) where {
    T1<:Union{FloatOrDual,UnionAbstractQuantity},
    T2<:Union{FloatOrDual,UnionAbstractQuantity},
}
    T = promote_type(T1, T2)
    if isinteger(y)
        y < zero(y) && iszero(x) && return T(NaN)
    else
        y > zero(y) && x < zero(x) && return T(NaN)
        y < zero(y) && x <= zero(x) && return T(NaN)
    end
    return x^y
end
function safe_log(x::T)::T where {T<:FloatOrDual}
    return x > zero(x) ? log(x) : T(NaN)
end
function safe_log2(x::T)::T where {T<:FloatOrDual}
    return x > zero(x) ? log2(x) : T(NaN)
end
function safe_log10(x::T)::T where {T<:FloatOrDual}
    return x > zero(x) ? log10(x) : T(NaN)
end
function safe_log1p(x::T)::T where {T<:FloatOrDual}
    return x > -oneunit(x) ? log1p(x) : T(NaN)
end
function safe_asin(x::T)::T where {T<:FloatOrDual}
    return -oneunit(x) <= x <= oneunit(x) ? asin(x) : T(NaN)
end
function safe_acos(x::T)::T where {T<:FloatOrDual}
    return -oneunit(x) <= x <= oneunit(x) ? acos(x) : T(NaN)
end
function safe_acosh(x::T)::T where {T<:FloatOrDual}
    return x >= oneunit(x) ? acosh(x) : T(NaN)
end
function safe_atanh(x::T)::T where {T<:FloatOrDual}
    return -oneunit(x) <= x <= oneunit(x) ? atanh(x) : T(NaN)
end
function safe_sqrt(x::T)::T where {T<:FloatOrDual}
    return x >= zero(x) ? sqrt(x) : T(NaN)
end
# TODO: Should the above be made more generic, for, e.g., compatibility with units?

# Do not change the names of these operators, as
# they have special use in simplifications and printing.
square(x) = x * x
cube(x) = x * x * x
plus(x, y) = x + y
sub(x, y) = x - y
mult(x, y) = x * y
# Generics (for SIMD)
safe_pow(x, y) = x^y
safe_log(x) = log(x)
safe_log2(x) = log2(x)
safe_log10(x) = log10(x)
safe_log1p(x) = log1p(x)
safe_asin(x) = asin(x)
safe_acos(x) = acos(x)
safe_atanh(x) = atanh(x)
safe_acosh(x) = acosh(x)
safe_sqrt(x) = sqrt(x)

struct SafeLogDerivative{N} <: Function end
struct SafePowDerivative{A,B} <: Function end

@inline _scalar_one(::Type{T}) where {T<:AbstractFloat} = one(T)
@inline _scalar_one(::Type{<:Dual{<:Any,V}}) where {V} = _scalar_one(V)
@inline _scalar_one(::Type{Complex{T}}) where {T} = _scalar_one(T)
@inline _scalar_one(::Type{<:UnionAbstractQuantity{V}}) where {V} = _scalar_one(V)
@inline function _scalar_one(::Type{T}) where {T}
    U = float(real(eltype(T)))
    return U === T ? one(T) : _scalar_one(U)
end

@inline function _log_deriv_coeff(::Val{N}, one_r::R) where {N,R}
    c = isodd(N) ? one_r : -one_r
    for k in 1:(N - 1)
        c *= one_r * k
    end
    return c
end

@inline function _falling_factorial(y, ::Val{A}) where {A}
    one_r = _scalar_one(typeof(y))
    acc = y * one_r
    for k in 1:(A - 1)
        acc = acc * (y - one_r * k)
    end
    return acc
end

@inline function _pow_poly_step(c::NTuple{M,C}, yk, one_r::R) where {M,C,R}
    return ntuple(Val(M)) do i
        @inbounds i < M ? yk * c[i] + (one_r * i) * c[i + 1] : yk * c[i]
    end
end

@inline function _pow_poly(y, L, ::Val{A}, ::Val{B}) where {A,B}
    A == 0 && return Base.literal_pow(^, L, Val(B))
    one_r = _scalar_one(typeof(y))
    y0 = y * one_r
    c = ntuple(i -> i == B + 1 ? one(y0) : zero(y0), Val(B + 1))
    for k in 0:(A - 1)
        c = _pow_poly_step(c, y0 - one_r * k, one_r)
    end
    acc = @inbounds c[B + 1] * one(L)
    for i in B:-1:1
        acc = @inbounds muladd(acc, L, c[i])
    end
    return acc
end

function (::SafeLogDerivative{N})(x::T)::T where {N,T<:FloatOrDual}
    return if x > zero(x)
        _log_deriv_coeff(Val(N), _scalar_one(T)) * inv(Base.literal_pow(^, x, Val(N)))
    else
        T(NaN)
    end
end
function (::SafeLogDerivative{N})(x) where {N}
    return _log_deriv_coeff(Val(N), _scalar_one(typeof(x))) *
           inv(Base.literal_pow(^, x, Val(N)))
end

function (::SafePowDerivative{A,B})(
    x::T1, y::T2
) where {
    A,
    B,
    T1<:Union{FloatOrDual,UnionAbstractQuantity},
    T2<:Union{FloatOrDual,UnionAbstractQuantity},
}
    T = promote_type(T1, T2)
    (isnan(x) || isnan(y)) && return T(NaN)
    one_r = _scalar_one(T2)
    if B == 0
        p = _falling_factorial(y, Val(A))
        # Short-circuit before safe_pow(0, negative) produces 0 * NaN for integer exponents.
        iszero(p) && return zero(T)
        return convert(T, p * safe_pow(x, y - one_r * A))
    else
        if x > zero(x)
            L = log(x)
            p = _pow_poly(y, L, Val(A), Val(B))
            return convert(T, (A == 0 ? x^y : x^(y - one_r * A)) * p)
        elseif iszero(x) && y > one_r * A
            return zero(T)
        else
            return T(NaN)
        end
    end
end
function (::SafePowDerivative{A,B})(x::Complex, y::Complex) where {A,B}
    T = promote_type(typeof(x), typeof(y))
    one_r = _scalar_one(typeof(y))
    if B == 0
        p = _falling_factorial(y, Val(A))
        if !isnan(x) && !isnan(y) && iszero(p)
            return zero(T)
        end
        return convert(T, p * x^(y - one_r * A))
    else
        L = log(x)
        p = _pow_poly(y, L, Val(A), Val(B))
        return convert(T, (A == 0 ? x^y : x^(y - one_r * A)) * p)
    end
end
function (::SafePowDerivative{A,B})(x, y) where {A,B}
    one_r = _scalar_one(typeof(y))
    if B == 0
        return _falling_factorial(y, Val(A)) * x^(y - one_r * A)
    else
        L = log(x)
        return (A == 0 ? x^y : x^(y - one_r * A)) * _pow_poly(y, L, Val(A), Val(B))
    end
end

function DynamicDiff.operator_derivative(::typeof(safe_log), ::Val{1}, ::Val{1})
    return SafeLogDerivative{1}()
end
function DynamicDiff.operator_derivative(
    ::SafeLogDerivative{N}, ::Val{1}, ::Val{1}
) where {N}
    return SafeLogDerivative{N + 1}()
end
function DynamicDiff.operator_derivative(::typeof(safe_pow), ::Val{2}, ::Val{1})
    return SafePowDerivative{1,0}()
end
function DynamicDiff.operator_derivative(::typeof(safe_pow), ::Val{2}, ::Val{2})
    return SafePowDerivative{0,1}()
end
function DynamicDiff.operator_derivative(
    ::SafePowDerivative{A,B}, ::Val{2}, ::Val{1}
) where {A,B}
    return SafePowDerivative{A + 1,B}()
end
function DynamicDiff.operator_derivative(
    ::SafePowDerivative{A,B}, ::Val{2}, ::Val{2}
) where {A,B}
    return SafePowDerivative{A,B + 1}()
end

function neg(x)
    return -x
end
function greater(x, y)
    return (x > y) * one(x)
end
function less(x, y)
    return (x < y) * one(x)
end
function greater_equal(x, y)
    return (x >= y) * one(x)
end
function less_equal(x, y)
    return (x <= y) * one(x)
end
function cond(x, y)
    return (x > zero(x)) * y
end
function relu(x)
    return (x > zero(x)) * x
end
function logical_or(x, y)
    return ((x > zero(x)) | (y > zero(y))) * one(x)
end
function logical_and(x, y)
    return ((x > zero(x)) & (y > zero(y))) * one(x)
end

# COV_EXCL_START
# Strings
DE.get_op_name(::typeof(safe_pow)) = "^"
DE.get_op_name(::typeof(safe_log)) = "log"
DE.get_op_name(::typeof(safe_log2)) = "log2"
DE.get_op_name(::typeof(safe_log10)) = "log10"
DE.get_op_name(::typeof(safe_log1p)) = "log1p"
DE.get_op_name(::typeof(safe_asin)) = "asin"
DE.get_op_name(::typeof(safe_acos)) = "acos"
DE.get_op_name(::typeof(safe_acosh)) = "acosh"
DE.get_op_name(::typeof(safe_atanh)) = "atanh"
DE.get_op_name(::typeof(safe_sqrt)) = "sqrt"
DE.get_op_name(::SafeLogDerivative{N}) where {N} = repeat("∂", N) * "log"
function DE.get_op_name(::SafePowDerivative{A,B}) where {A,B}
    return repeat("∂₁", A) * repeat("∂₂", B) * "[^]"
end

# Strings that only get printed for pretty printing,
# but not when saving to the file
DE.get_pretty_op_name(::typeof(greater)) = ">"
DE.get_pretty_op_name(::typeof(less)) = "<"
DE.get_pretty_op_name(::typeof(greater_equal)) = ">="
DE.get_pretty_op_name(::typeof(less_equal)) = "<="

# Expression algebra
DE.declare_operator_alias(::typeof(safe_pow), ::Val{2}) = ^
DE.declare_operator_alias(::typeof(greater), ::Val{2}) = >
DE.declare_operator_alias(::typeof(less), ::Val{2}) = <
DE.declare_operator_alias(::typeof(greater_equal), ::Val{2}) = >=
DE.declare_operator_alias(::typeof(less_equal), ::Val{2}) = <=
DE.declare_operator_alias(::typeof(safe_log), ::Val{1}) = log
DE.declare_operator_alias(::typeof(safe_log2), ::Val{1}) = log2
DE.declare_operator_alias(::typeof(safe_log10), ::Val{1}) = log10
DE.declare_operator_alias(::typeof(safe_log1p), ::Val{1}) = log1p
DE.declare_operator_alias(::typeof(safe_asin), ::Val{1}) = asin
DE.declare_operator_alias(::typeof(safe_acos), ::Val{1}) = acos
DE.declare_operator_alias(::typeof(safe_acosh), ::Val{1}) = acosh
DE.declare_operator_alias(::typeof(safe_atanh), ::Val{1}) = atanh
DE.declare_operator_alias(::typeof(safe_sqrt), ::Val{1}) = sqrt

# Deprecated operations:
@deprecate pow(x, y) safe_pow(x, y)
@deprecate pow_abs(x, y) safe_pow(x, y)

# For static analysis tools:
@ignore pow(x, y) = safe_pow(x, y)
@ignore pow_abs(x, y) = safe_pow(x, y)

# Actual mappings used for evaluation
get_safe_op(op::F) where {F<:Function} = op
get_safe_op(::typeof(^)) = safe_pow
get_safe_op(::typeof(log)) = safe_log
get_safe_op(::typeof(log2)) = safe_log2
get_safe_op(::typeof(log10)) = safe_log10
get_safe_op(::typeof(log1p)) = safe_log1p
get_safe_op(::typeof(asin)) = safe_asin
get_safe_op(::typeof(acos)) = safe_acos
get_safe_op(::typeof(sqrt)) = safe_sqrt
get_safe_op(::typeof(acosh)) = safe_acosh
get_safe_op(::typeof(atanh)) = safe_atanh
get_safe_op(::typeof(>)) = greater
get_safe_op(::typeof(<)) = less
get_safe_op(::typeof(>=)) = greater_equal
get_safe_op(::typeof(<=)) = less_equal
# COV_EXCL_STOP

end
