import Mathlib

open scoped Pointwise

def wishpool_target_prop : Prop :=
  ∀ h : ℕ, 2 ≤ h → ∀ A : Finset ℤ, A.card = 4 →
    ∃ B : Finset ℤ, B.card = 4 ∧
      B ⊆ Finset.Icc 0 (↑(Nat.choose (h+2) 2 + if h % 2 = 1 then 1 else 0)) ∧
      (nsmulRec h B).card = (nsmulRec h A).card
