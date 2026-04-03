/-
  Erdos Problem #40 - Lean 4 Formalization

  Main Theorem: For g(N) → ∞, if |A ∩ [1,N]| >> √N/g(N),
  then limsup (1_A * 1_A)(n) = ∞

  This file imports all components of the complete proof.
-/

-- Import all layers in dependency order
import Erdos40.Axioms
import Erdos40.Definitions
import Erdos40.BasicLemmas
import Erdos40.IntermediateLemmas
import Erdos40.KeyLemmas
import Erdos40.Propositions
import Erdos40.MainTheorem
