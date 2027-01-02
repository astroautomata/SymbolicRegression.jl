"""Useful functions to be used throughout the library."""
module UtilsModule

using Printf: @printf
using MacroTools: splitdef
using StyledStrings: StyledStrings
using Random: AbstractRNG, default_rng
using DispatchDoctor: @unstable
using Compat: allequal

@unstable @inline function strictmap(f, xs...)
    allequal(length, xs) || throw(DimensionMismatch("collections must have equal lengths"))
    return map(f, xs...)
end

macro ignore(args...) end

const pseudo_time = Ref(0)

function get_birth_order(; deterministic::Bool=false)::Int
    """deterministic gives a birth time with perfect resolution, but is not thread safe."""
    if deterministic
        global pseudo_time
        pseudo_time[] += 1
        return pseudo_time[]
    else
        resolution = 1e7
        return round(Int, resolution * time())
    end
end

function is_anonymous_function(op)
    op_string = string(nameof(op))
    return length(op_string) > 1 &&
           op_string[1] == '#' &&
           op_string[2] in ('1', '2', '3', '4', '5', '6', '7', '8', '9')
end
precompile(Tuple{typeof(is_anonymous_function),Function})

get_base_type(::Type{Complex{BT}}) where {BT} = BT

const subscripts = ('₀', '₁', '₂', '₃', '₄', '₅', '₆', '₇', '₈', '₉')
function subscriptify(number::Integer)
    return join([subscripts[i + 1] for i in reverse(digits(number))])
end

"""
    split_string(s::AbstractString, n::Integer)

```jldoctest
julia> split_string("abcdefgh", 3)
["abc", "def", "gh"]
```
"""
function split_string(s::AbstractString, n::Integer)
    length(s) <= n && return [s]
    # Due to unicode characters, need to split only at valid indices:
    I = eachindex(s) |> collect
    return [s[I[i]:I[min(i + n - 1, end)]] for i in 1:n:length(s)]
end

function poisson_sample(rng::AbstractRNG, λ::T) where {T}
    iszero(λ) && return 0
    k, p, L = 0, one(T), exp(-λ)
    while p > L
        k += 1
        p *= rand(rng, T)
    end
    return k - 1
end
function poisson_sample(λ::T) where {T}
    return poisson_sample(default_rng(), λ)
end

"""
    @save_kwargs variable function ... end

Save the kwargs and their default values to a variable as a constant.
This is to be used to create these same kwargs in other locations.
"""
macro save_kwargs(log_variable, fdef)
    return esc(_save_kwargs(log_variable, fdef))
end
function _save_kwargs(log_variable::Symbol, fdef::Expr)
    def = splitdef(fdef)
    # Get kwargs:
    kwargs = copy(def[:kwargs])
    kwargs = map(kwargs) do k
        # If it's a macrocall for @nospecialize
        if k.head == :macrocall && string(k.args[1]) == "@nospecialize"
            # Find the actual argument - it's the last non-LineNumberNode argument
            inner_arg = last(filter(arg -> !(arg isa LineNumberNode), k.args))
            return inner_arg
        end
        return k
    end
    kwargs = filter(kwargs) do k
        # Filter ...:
        k.head == :... && return false
        # Filter other deprecated kwargs:
        startswith(string(first(k.args)), "deprecated") && return false
        return true
    end
    return quote
        $(Base).@__doc__ $fdef
        const $log_variable = $kwargs
    end
end

json_write(args...; kws...) = error("Please load the JSON.jl package.")

"""
    PerTaskCache{T,F}

A per-task cache that allows us to avoid repeated locking.
"""
struct PerTaskCache{T,F<:Function}
    constructor::F

    PerTaskCache{T}(constructor::F) where {T,F} = new{T,F}(constructor)
    PerTaskCache{T}() where {T} = PerTaskCache{T}(() -> T())
end

function Base.getindex(cache::PerTaskCache{T}) where {T}
    tls = Base.task_local_storage()
    if haskey(tls, cache)
        return tls[cache]::T
    else
        value = cache.constructor()::T
        tls[cache] = value
        return value
    end
end

function Base.setindex!(cache::PerTaskCache{T}, value) where {T}
    tls = Base.task_local_storage()
    tls[cache] = convert(T, value)
    return value
end

# https://discourse.julialang.org/t/performance-of-hasmethod-vs-try-catch-on-methoderror/99827/14
# Faster way to catch method errors:
@enum IsGood::Int8 begin
    Good
    Bad
    Undefined
end
const SafeFunctions = PerTaskCache{Dict{Type,IsGood}}()

function safe_call(f::F, x::T, default::D) where {F,T<:Tuple,D}
    thread_cache = SafeFunctions[]
    status = get(thread_cache, Tuple{F,T}, Undefined)
    status == Good && return (f(x...)::D, true)
    status == Bad && return (default, false)

    output = try
        (f(x...)::D, true)
    catch e
        !isa(e, MethodError) && rethrow(e)
        (default, false)
    end
    if output[2]
        thread_cache[Tuple{F,T}] = Good
    else
        thread_cache[Tuple{F,T}] = Bad
    end
    return output
end

@static if VERSION >= v"1.11.0-"
    @eval begin
        const AnnotatedIOBuffer = Base.AnnotatedIOBuffer
        const AnnotatedString = Base.AnnotatedString
    end
else
    @eval begin
        const AnnotatedIOBuffer = StyledStrings.AnnotatedStrings.AnnotatedIOBuffer
        const AnnotatedString = StyledStrings.AnnotatedStrings.AnnotatedString
    end
end

dump_buffer(buffer::IOBuffer) = String(take!(buffer))
function dump_buffer(buffer::AnnotatedIOBuffer)
    return AnnotatedString(dump_buffer(buffer.io), buffer.annotations)
end

struct FixKws{F,KWS}
    f::F
    kws::KWS
end
function FixKws(f::F; kws...) where {F}
    return FixKws{F,typeof(kws)}(f, kws)
end
function (f::FixKws{F,KWS})(args::Vararg{Any,N}) where {F,KWS,N}
    return f.f(args...; f.kws...)
end

@unstable function stable_get!(f::F, dict, key) where {F}
    return get!(f, dict, key)::(Base.promote_op(f))
end

end
