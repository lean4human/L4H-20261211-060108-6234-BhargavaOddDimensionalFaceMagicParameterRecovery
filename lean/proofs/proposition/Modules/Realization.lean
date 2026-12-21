import EvenChoices
import SubsetFourier

open Finset
open scoped BigOperators

def Bhargava.realizes {n : ℕ} (E : Finset ℝ) (a : ℝ) (b : Option (Fin n) → ℝ) : Prop :=
  ∀ x : ℝ, x ∈ E ↔ ∃ s : Finset (Fin n), Even s.card ∧
    (x = a + s.sum (fun i => b (some i)) ∨ x = a + b none + s.sum (fun i => b (some i)))

theorem Bhargava.image_evenChoices {n : ℕ} {E : Finset ℝ} {a : ℝ} {b : Option (Fin n) → ℝ}
    (hb : Bhargava.realizes E a b) :
    (Bhargava.evenChoices n).image (fun s => a + ∑ i ∈ s, b i) = E := by
  ext x
  rw [Finset.mem_image, hb x]
  have hsum (s : Finset (Option (Fin n))) :
      (∑ i ∈ s.erase none, b i) = ∑ j ∈ s.eraseNone, b (some j) := by
    rw [← Finset.map_some_eraseNone, Finset.sum_map]
    rfl
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s.eraseNone, Bhargava.mem_evenChoices.mp hs, ?_⟩
    by_cases hn : none ∈ s
    · right
      rw [add_assoc, ← hsum, add_comm (b none), Finset.sum_erase_add _ b hn]
    · left
      rw [← hsum, Finset.erase_eq_of_notMem hn]
  · rintro ⟨s, hs, rfl | rfl⟩
    · exact ⟨s.map Function.Embedding.some, Bhargava.mem_evenChoices.mpr (by simpa using hs),
        by simp [Finset.sum_map]⟩
    · exact ⟨s.insertNone, Bhargava.mem_evenChoices.mpr (by simpa using hs),
        by simp [add_assoc]⟩

theorem Bhargava.entries_inj {n : ℕ} (hn : Odd n) {E : Finset ℝ}
    (hcard : E.card = 2 ^ n) {a : ℝ} {b : Option (Fin n) → ℝ}
    (hb : Bhargava.realizes E a b) :
    Set.InjOn (fun s : Finset (Option (Fin n)) => a + ∑ i ∈ s, b i)
      (Bhargava.evenChoices n) := by
  apply Finset.card_image_iff.mp
  rw [Bhargava.image_evenChoices hb, hcard, Bhargava.card_evenChoices hn]

theorem Bhargava.sum_over_entries {n : ℕ} (hn : Odd n) {E : Finset ℝ}
    (hcard : E.card = 2 ^ n) {a : ℝ} {b : Option (Fin n) → ℝ} (hb : Bhargava.realizes E a b)
    {A : Type*} [AddCommMonoid A] (f : ℝ → A) :
    (∑ s ∈ Bhargava.evenChoices n, f (a + ∑ i ∈ s, b i)) = ∑ x ∈ E, f x := by
  rw [← Bhargava.image_evenChoices hb, Finset.sum_image (Bhargava.entries_inj hn hcard hb)]

theorem Bhargava.total_eq {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {E : Finset ℝ}
    (hcard : E.card = 2 ^ n) {a : ℝ} {b c : Option (Fin n) → ℝ}
    (hb : Bhargava.realizes E a b) (hc : Bhargava.realizes E a c) :
    (∑ i, b i) = ∑ i, c i := by
  have he := (Bhargava.sum_over_entries hn hcard hb (fun x => x - a)).trans
    (Bhargava.sum_over_entries hn hcard hc (fun x => x - a)).symm
  simp only [add_sub_cancel_left] at he
  have hsum := (Bhargava.sum_evenChoices hn3 b).symm.trans
    ((congrArg (fun t : ℝ => 2 * t) he).trans (Bhargava.sum_evenChoices hn3 c))
  exact mul_left_cancel₀ (by rw [Bhargava.card_evenChoices hn]; positivity) hsum

theorem Bhargava.absMultiset_eq {n : ℕ} (hn : Odd n) {E : Finset ℝ}
    (hcard : E.card = 2 ^ n) {a : ℝ} {b c : Option (Fin n) → ℝ}
    (hb : Bhargava.realizes E a b) (hc : Bhargava.realizes E a c)
    (htotal : (∑ i, b i) = ∑ i, c i) :
    Multiset.map (fun i => |b i|) univ.val = Multiset.map (fun i => |c i|) univ.val := by
  apply Bhargava.eq_of_cosProduct_eq
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact abs_nonneg _
  · simp
  · intro t
    rw [Bhargava.cosProduct_univ, Bhargava.cosProduct_univ]
    let F (x : ℝ) : ℂ :=
      Complex.exp (↑(t * (2 * (x - a) - ∑ i, b i)) * Complex.I) +
      Complex.exp (↑(t * (-(2 * (x - a) - ∑ i, b i))) * Complex.I)
    have hf (g : Option (Fin n) → ℝ) (hg : Bhargava.realizes E a g)
        (hgtotal : (∑ i, g i) = ∑ i, b i) :
        ((2 : ℂ) ^ Fintype.card (Option (Fin n))) * ↑(∏ i, Real.cos (t * g i)) =
          ∑ x ∈ E, F x := by
      rw [Bhargava.fourier_prod, Bhargava.sum_all_subsets hn,
        ← Bhargava.sum_over_entries hn hcard hg F]
      apply Finset.sum_congr rfl
      intro s _
      simp only [F, add_sub_cancel_left]
      have hcomp : (∑ i ∈ sᶜ, g i) = (∑ i, b i) - ∑ i ∈ s, g i := by
        linarith only [Finset.sum_add_sum_compl s g, hgtotal]
      rw [hgtotal, hcomp]
      rw [show 2 * ((∑ i, b i) - ∑ i ∈ s, g i) - ∑ i, b i =
        -(2 * (∑ i ∈ s, g i) - ∑ i, b i) by ring]
    exact_mod_cast mul_left_cancel₀ (show (2 : ℂ) ^ Fintype.card (Option (Fin n)) ≠ 0 from pow_ne_zero _ (by norm_num))
      ((hf b hb rfl).trans (hf c hc htotal.symm).symm)
