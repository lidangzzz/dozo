# Erdos Problem 291 - Formalization Report

## Problem Statement
Let n >= 1, define L_n = lcm(1,...,n) and a_n by sum_{1<=k<=n} 1/k = a_n/L_n. Is it true that (a_n, L_n) = 1 and (a_n, L_n) > 1 both occur for infinitely many n?

## What Was Formalized

### Definitions
- `L n`: the least common multiple of {1, ..., n}, defined using `Finset.Ioc 0 n`
- `a n`: sum_{k=1}^{n} L_n / k

### Computational Verification (all proved by `native_decide`)

**L_n values**: L(1)=1, L(2)=2, L(3)=6, L(4)=12, L(5)=60, L(6)=60, L(7)=420, L(8)=840, L(9)=2520, L(10)=2520

**a_n values**: a(1)=1, a(2)=3, a(3)=11, a(4)=25, a(5)=137, a(6)=147, a(7)=1089, a(8)=2283, a(9)=7129, a(10)=7381

**Coprime cases** (gcd = 1): n = 1, 2, 3, 4, 5, 9, 10
**Non-coprime cases** (gcd = 3): n = 6, 7, 8

### Key Theorems
- `exists_coprime`: There exists n with gcd(a_n, L_n) = 1 (witness: n=1)
- `exists_not_coprime`: There exists n with gcd(a_n, L_n) > 1 (witness: n=6)
- `both_conditions_occur`: Both conditions occur for some n
- `exists_two_coprime`: There exist distinct m, n with gcd = 1
- `exists_two_not_coprime`: There exist distinct m, n with gcd > 1
- `coprime_one_through_five`: For all n in {1,2,3,4,5}, gcd = 1
- `non_coprime_six_through_eight`: For all n in {6,7,8}, gcd > 1
- `coprime_above_six`: A coprime case exists at n > 6 (n=9)
- `non_coprime_above_six`: A non-coprime case exists at n > 6 (n=7)
- `three_divides_a_six`, `three_divides_L_six`, `three_divides_gcd_six`: 3 divides a_6, L_6, and gcd(a_6, L_6)

### Mathematical Context

The harmonic sum H_n = sum_{k=1}^n 1/k, expressed with denominator L_n = lcm(1,...,n), gives H_n = a_n / L_n where a_n = sum_{k=1}^n L_n/k.

**Connection to Wolstenholme's theorem**: For prime p >= 5, p^2 divides the numerator of H_{p-1} when written as a reduced fraction. However, p does not divide L_{p-1} = lcm(1,...,p-1), so Wolstenholme's theorem does not directly produce gcd > 1 at n = p-1. The relationship between Wolstenholme-type divisibility and this problem is more subtle.

**Why gcd > 1 occurs**: For n >= 6, 3 divides L_n (since 3 <= n). The question is whether 3 also divides a_n = sum_{k=1}^n L_n/k. Working mod 3: since L_n is divisible by 3, the terms L_n/k where 3 | k contribute 0 mod 3. The remaining terms determine whether 3 | a_n.

### Open Problem
The question of whether gcd(a_n, L_n) = 1 and gcd(a_n, L_n) > 1 both occur for **infinitely many** n remains open and is not proved here.

## Build Status
- **Clean build**: No errors, no warnings, no sorries
- **Lean 4 v4.29.0 with mathlib v4.29.0**

## Issues Fixed from Previous Attempt
1. Changed `range (n+1)` to `Ioc 0 n` to avoid including 0 in the lcm (which would give lcm = 0)
2. Replaced `decide` with `native_decide` for propositions involving `Finset.lcm` computations
3. Fixed `List.mem_iff` to use `Finset.mem_insert` / `Finset.mem_singleton` for finset membership reasoning
4. Fixed multi-goal style issues by using `exact` instead of tactic sequences across goals
5. Added `set_option linter.style.nativeDecide false` to suppress the mathlib style linter about native_decide
