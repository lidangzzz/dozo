/-
  Erdos Problem #40 - Main Theorem

  STATUS: OPEN PROBLEM

  This problem was posed by Paul Erdos and remains unsolved.
  A complete proof would require deep results from additive combinatorics.
-/

import Erdos40.Definitions
import Erdos40.BasicLemmas
import Erdos40.KeyLemmas

namespace Erdos40

/-- Main theorem statement -/
theorem main_theorem (A : Set ℕ) (g : ℕ → ℝ) (h : Erdos40Condition A g) :
    UnboundedConvolution A := key_lemma A g h

end Erdos40
