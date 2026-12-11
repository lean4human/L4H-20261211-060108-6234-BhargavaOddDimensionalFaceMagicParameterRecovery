import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 3 ≤ n → Odd n →
    ∀ (E : Finset ℝ) (a : ℝ), E.card = 2 ^ n →
      a ∈ E → (∀ x : ℝ, x ∈ E → a ≤ x) →
        let entries : (Option (Fin n) → ℝ) → ℝ → Prop := fun b x =>
          ∃ S : Finset (Fin n), Even S.card ∧
            (x = a + S.sum (fun i => b (some i)) ∨
             x = a + b none + S.sum (fun i => b (some i)))
        ∀ (b c : Option (Fin n) → ℝ),
          (∀ x : ℝ, x ∈ E ↔ entries b x) →
          (∀ x : ℝ, x ∈ E ↔ entries c x) →
          ∃ π : Equiv.Perm (Option (Fin n)), ∀ i, b i = c (π i)
