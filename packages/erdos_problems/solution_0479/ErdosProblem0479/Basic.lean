/-
Erdős Problem #479: Is it true that, for all k ≠ 1, there are infinitely many n
such that 2^n ≡ k (mod n)?

We prove two partial results:
1. For k = 0: There are infinitely many n with 2^n ≡ 0 (mod n).
   Proof: n = 2^m works for all m ≥ 1.
2. For k = 2: There are infinitely many n with 2^n ≡ 2 (mod n).
   Proof: Every prime p satisfies 2^p ≡ 2 (mod p) by Fermat's Little Theorem,
   and there are infinitely many primes by Euclid's theorem.
-/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace Erdos479

-- ============================================================================
-- Part 1: k = 0 case
-- For m ≥ 1, n = 2^m satisfies 2^n ≡ 0 (mod n), i.e., 2^m | 2^(2^m).
-- ============================================================================

/-- For m ≥ 1, we have m ≤ 2^m. Proved by strong induction on m. -/
lemma le_two_pow_self (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => omega
    | 1 => omega
    | m + 2 =>
      have hm' : 1 ≤ m + 1 := by omega
      have ih' : m + 1 ≤ 2 ^ (m + 1) := ih (m + 1) (by omega) hm'
      calc m + 2 ≤ 2 ^ (m + 1) + 1 := by omega
        _ ≤ 2 ^ (m + 1) + 2 ^ (m + 1) := by omega
        _ = 2 ^ (m + 2) := by rw [Nat.pow_succ]; ring

/-- For m ≥ 1, 2^m divides 2^(2^m). -/
lemma two_pow_self_dvd (m : ℕ) (hm : 1 ≤ m) : (2 : ℕ) ^ m ∣ (2 : ℕ) ^ (2 ^ m) := by
  have h : m ≤ 2 ^ m := le_two_pow_self m hm
  use 2 ^ (2 ^ m - m)
  rw [← pow_add]
  congr 1
  omega

/-- For m ≥ 1, 2^(2^m) ≡ 0 (mod 2^m). -/
lemma two_pow_mod_self_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℕ) ^ (2 ^ m) % (2 ^ m) = 0 :=
  Nat.dvd_iff_mod_eq_zero.mp (two_pow_self_dvd m hm)

/-- The sequence n ↦ 2^n is injective on ℕ. -/
lemma two_pow_injective : Function.Injective (fun m : ℕ => (2 : ℕ) ^ m) := by
  intro m1 m2 h
  simpa using congrArg (Nat.log 2) h

/-- The set {n : ℕ | 2^n ≡ 0 (mod n)} is infinite. -/
theorem infinite_k_zero : Set.Infinite {n : ℕ | (2 : ℕ) ^ n % n = 0} := by
  have h_inj : Function.Injective (fun m : ℕ => (2 : ℕ) ^ (m + 1)) := by
    intro m1 m2 h
    have h_mul : (2 : ℕ) ^ m1 * 2 = (2 : ℕ) ^ m2 * 2 := by
      simpa [Nat.pow_succ] using h
    have h_eq : (2 : ℕ) ^ m1 = (2 : ℕ) ^ m2 :=
      Nat.eq_of_mul_eq_mul_right (show (0 : ℕ) < 2 by omega) h_mul
    exact two_pow_injective h_eq
  have h_range_infinite : Set.Infinite (Set.range fun m : ℕ => (2 : ℕ) ^ (m + 1)) :=
    Set.infinite_range_of_injective h_inj
  apply Set.Infinite.mono (s := Set.range fun m : ℕ => (2 : ℕ) ^ (m + 1))
  · rintro n ⟨m, rfl⟩
    exact two_pow_mod_self_eq_zero (m + 1) (by omega)
  · exact h_range_infinite

-- ============================================================================
-- Part 2: k = 2 case
-- For every prime p, 2^p ≡ 2 (mod p) by Fermat's Little Theorem.
-- Since there are infinitely many primes, we get infinitely many n.
-- ============================================================================

/-- For any prime p, 2^p ≡ 2 (mod p), by Fermat's Little Theorem.
    Uses ZMod.pow_card: x ^ p = x for all x : ZMod p. -/
lemma fermat_two_prime (p : ℕ) [hp : Fact p.Prime] :
    (2 : ℕ) ^ p % p = 2 % p := by
  have h_fermat : (2 : ZMod p) ^ p = 2 := ZMod.pow_card 2
  suffices h : (@Nat.cast (ZMod p) _ (2 ^ p)) = (@Nat.cast (ZMod p) _ 2) by
    have h_val := congr_arg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast] at h_val
    exact h_val
  rw [Nat.cast_pow]
  exact h_fermat

/-- The set {n : ℕ | 2^n ≡ 2 (mod n)} is infinite.
    Every prime p satisfies 2^p ≡ 2 (mod p) by Fermat's Little Theorem,
    and the set of primes is infinite by Euclid's theorem. -/
theorem infinite_k_two : Set.Infinite {n : ℕ | (2 : ℕ) ^ n % n = 2 % n} := by
  have h_primes : Set.Infinite {p : ℕ | p.Prime} := Nat.infinite_setOf_prime
  apply Set.Infinite.mono (s := {p : ℕ | p.Prime})
  · rintro p (hp : p.Prime)
    have : Fact p.Prime := ⟨hp⟩
    exact fermat_two_prime p
  · exact h_primes

-- ============================================================================
-- Concrete examples
-- ============================================================================

/-- n = 2: 2^2 = 4, 4 mod 2 = 0. -/
example : (2 : ℕ) ^ 2 % 2 = 0 := by norm_num

/-- n = 4: 2^4 = 16, 16 mod 4 = 0. -/
example : (2 : ℕ) ^ 4 % 4 = 0 := by norm_num

/-- n = 8: 2^8 = 256, 256 mod 8 = 0. -/
example : (2 : ℕ) ^ 8 % 8 = 0 := by norm_num

/-- n = 3: 2^3 = 8, 8 mod 3 = 2. -/
example : (2 : ℕ) ^ 3 % 3 = 2 := by norm_num

/-- n = 5: 2^5 = 32, 32 mod 5 = 2. -/
example : (2 : ℕ) ^ 5 % 5 = 2 := by norm_num

/-- n = 7: 2^7 = 128, 128 mod 7 = 2. -/
example : (2 : ℕ) ^ 7 % 7 = 2 := by norm_num

end Erdos479
