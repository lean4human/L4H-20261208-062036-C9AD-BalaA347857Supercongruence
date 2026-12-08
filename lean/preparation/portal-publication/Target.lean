import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Defs

/-- The factorial ratio in OEIS A347857, with fractional factorials given by Gamma. -/
noncomputable def BalaA347857.term (n : ℕ) : ℝ :=
  ((Nat.factorial (6 * n) : ℝ) /
    ((Nat.factorial (3 * n) : ℝ) * (Nat.factorial (2 * n) : ℝ))) *
    (Real.Gamma (1 + 3 * (n : ℝ) / 2) / Real.Gamma (1 + 5 * (n : ℝ) / 2))

/-- Integer congruence between the two exact sequence values at successive powers of p. -/
def wishpool_target_prop : Prop :=
  ∀ p n k : ℕ, Nat.Prime p → 5 ≤ p → 0 < n → 0 < k →
    ∃ x y : ℤ,
      (x : ℝ) = BalaA347857.term (n * p ^ k) ∧
      (y : ℝ) = BalaA347857.term (n * p ^ (k - 1)) ∧
      Int.ModEq ((p : ℤ) ^ (3 * k)) x y
