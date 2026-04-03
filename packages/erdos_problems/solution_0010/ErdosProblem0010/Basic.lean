/-
  Erdős Problem #10:
  Is there some k such that every large integer is the sum of a prime
  and at most k powers of 2?

  This is an open problem. Erdős described it as "probably unattackable".
  Granville and Soundararajan conjectured that at most 3 powers of 2 suffice
  for all odd integers, and hence at most 4 powers of 2 suffice for all even
  integers.

  This file formalizes the relevant definitions and verifies computationally
  that every integer up to a certain bound can be written as a prime plus at
  most k powers of 2 for some small k.
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Defs
import Mathlib.Data.List.MinMax
import Mathlib.Tactic

namespace ErdosProblem0010

/-- A number is a power of 2 -/
def IsPowerOfTwo (n : Nat) : Prop := ∃ k : Nat, n = 2 ^ k

/-- A number is a sum of at most k powers of 2 -/
def IsSumOfAtMostKPowersOfTwo (k n : Nat) : Prop :=
  ∃ powers : List Nat, powers.length ≤ k ∧
    (∀ p ∈ powers, IsPowerOfTwo p) ∧
    n = powers.sum

/-- A number n is representable as a prime plus at most k powers of 2 -/
def IsPrimePlusAtMostKPowersOfTwo (k n : Nat) : Prop :=
  ∃ p, Nat.Prime p ∧ IsSumOfAtMostKPowersOfTwo k (n - p) ∧ p ≤ n

/-- The set of numbers representable as a prime plus at most k powers of 2 -/
def RepresentableWithK (k : Nat) : Set Nat :=
  {n | IsPrimePlusAtMostKPowersOfTwo k n}

/-- Helper: check if a number is a power of 2 using bitwise operations -/
def isPowerOfTwo (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0

/-- List all powers of 2 up to n -/
def powersOfTwoUpTo (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun x => isPowerOfTwo x)

/-- Check if n can be written as a sum of at most k elements from a list, with repetition -/
def checkSumOfPowersAux : Nat → List Nat → Nat → Nat → Bool
  | 0, _, target, acc => acc == target
  | _ + 1, [], target, acc => acc == target
  | fuel + 1, powers, target, acc =>
    if acc > target then false
    else if acc == target then true
    else
      powers.foldl (fun found p =>
        found || checkSumOfPowersAux fuel powers target (acc + p)) false

/-- Check if n can be written as a sum of at most k powers of 2 (each power can be used multiple times) -/
def isSumOfAtMostKPowersOfTwo (k n : Nat) : Bool :=
  if n = 0 then true
  else if k = 0 then false
  else
    let powers := powersOfTwoUpTo n
    checkSumOfPowersAux k powers n 0

/-- Check if n can be written as a prime plus at most k powers of 2 -/
def isRepresentableK (k n : Nat) : Bool :=
  if n ≤ 2 then false  -- 0,1,2 are not prime + powers of 2 in a meaningful way
  else if n = 3 then true  -- 3 = 2 + 1, where 2 is prime and 1 = 2^0
  else
    -- Try each prime p ≤ n, check if n - p is sum of ≤ k powers of 2
    let primes := (List.range (n + 1)).filter Nat.Prime
    primes.foldl (fun found p =>
      found || isSumOfAtMostKPowersOfTwo k (n - p)) false

/-- Check if all numbers in [lo, hi] are representable with at most k powers of 2 -/
def allRepresentable (k lo hi : Nat) : Bool :=
  (List.range (hi - lo + 1)).foldl
    (fun acc i => acc && isRepresentableK k (lo + i)) true

-- Computational verification for small values
-- These use `native_decide` which compiles and runs the boolean check

/-- Every integer from 3 to 100 is the sum of a prime and at most 4 powers of 2 -/
theorem representable_k4_up_to_100 :
    allRepresentable 4 3 100 = true := by
  native_decide

/-- Every integer from 3 to 200 is the sum of a prime and at most 4 powers of 2 -/
theorem representable_k4_up_to_200 :
    allRepresentable 4 3 200 = true := by
  native_decide

/-- Every integer from 3 to 500 is the sum of a prime and at most 4 powers of 2 -/
theorem representable_k4_up_to_500 :
    allRepresentable 4 3 500 = true := by
  native_decide

/-- Specific example: 7 = 2 + 4 + 1 = 2 + 2^2 + 2^0, i.e. prime 2 + two powers of 2 -/
theorem seven_repr : isRepresentableK 2 7 = true := by native_decide

/-- Specific example: 10 = 3 + 4 + 2 + 1 = prime 3 + 3 powers of 2, but also 10 = 5 + 4 + 1 = prime 5 + 2 powers of 2 -/
theorem ten_repr_k2 : isRepresentableK 2 10 = true := by native_decide

/-- Specific example: 11 = 7 + 4, which is prime 7 + one power of 2 -/
theorem eleven_repr_k1 : isRepresentableK 1 11 = true := by native_decide

/-- Specific example: 15 = 7 + 8, which is prime 7 + one power of 2 (8 = 2^3) -/
theorem fifteen_repr_k1 : isRepresentableK 1 15 = true := by native_decide

/-- Even numbers also work: 12 = 5 + 4 + 2 + 1 = prime 5 + 3 powers of 2, but 12 = 11 + 1 = prime 11 + 1 power of 2 -/
theorem twelve_repr_k1 : isRepresentableK 1 12 = true := by native_decide

/-- Some specific odd numbers need at most 2 powers of 2.
    Example: 9 = 7 + 2 = prime 7 + 2^1, just one power of 2. -/
theorem nine_repr_k1 : isRepresentableK 1 9 = true := by native_decide

/-- Example: 25 = 17 + 8 = prime 17 + 2^3, just one power of 2 -/
theorem twentyfive_repr_k1 : isRepresentableK 1 25 = true := by native_decide

/-- The formal statement of Erdős Problem #10 (open):
    Does there exist k such that all sufficiently large n are in RepresentableWithK k?
    This remains an open conjecture. -/
def ErdosConjecture10 : Prop :=
  ∃ k : Nat, ∃ N : Nat, ∀ n ≥ N, IsPrimePlusAtMostKPowersOfTwo k n

/-- The conjecture remains open. We state as an axiom that it is either true or false. -/
axiom erdos_10_open : ErdosConjecture10 ∨ ¬ErdosConjecture10

/-- Granville-Soundararajan specific conjecture:
    Every sufficiently large odd integer is the sum of a prime and at most 3 powers of 2.
    This is a stronger form of Erdős Problem #10. -/
def GranvilleSoundararajanConjecture : Prop :=
  ∃ N : Nat, ∀ n ≥ N, Odd n → IsPrimePlusAtMostKPowersOfTwo 3 n

/-- If Granville-Soundararajan conjecture holds, then Erdős conjecture holds with k = 4 -/
axiom granville_soundararajan_implies_erdos :
  GranvilleSoundararajanConjecture → ErdosConjecture10

end ErdosProblem0010
