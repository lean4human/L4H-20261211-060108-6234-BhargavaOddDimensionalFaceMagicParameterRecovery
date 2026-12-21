import Target
import Realization
import RecoverSigns

open Finset
open scoped BigOperators

theorem Bhargava.unique_negative {n : ℕ} {E : Finset ℝ} {a : ℝ}
    (hmin : ∀ x ∈ E, a ≤ x) {b : Option (Fin n) → ℝ} (hb : Bhargava.realizes E a b) :
    ∀ i j, b i < 0 → b j < 0 → i = j := by
  have hnone : 0 ≤ b none := by
    have hmem := (hb (a + b none)).mpr
      ⟨∅, by simp, Or.inr (by simp)⟩
    linarith only [hmin _ hmem]
  have hpair (i j : Fin n) (hij : i ≠ j) : 0 ≤ b (some i) + b (some j) := by
    have hmem := (hb (a + (b (some i) + b (some j)))).mpr
      ⟨{i, j}, by rw [Finset.card_pair hij]; decide,
        Or.inl (by simp [Finset.sum_pair hij])⟩
    linarith only [hmin _ hmem]
  rintro (_ | i) (_ | j) hi hj
  · rfl
  · exact False.elim (hi.not_ge hnone)
  · exact False.elim (hj.not_ge hnone)
  · have heq : i = j := by
      by_contra hne
      linarith only [hi, hj, hpair i j hne]
    rw [heq]

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn hnodd E a hcard _ hmin _ b c hb hc
  have htotal := Bhargava.total_eq hnodd hn hcard hb hc
  exact Bhargava.recover_signs b c (Bhargava.unique_negative hmin hb)
    (Bhargava.unique_negative hmin hc) htotal (Bhargava.absMultiset_eq hnodd hcard hb hc htotal)
