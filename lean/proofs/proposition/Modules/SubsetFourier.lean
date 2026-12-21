import Magnitudes

open Finset
open scoped BigOperators

theorem Bhargava.cosProduct_univ {ι : Type*} [Fintype ι] (b : ι → ℝ) (t : ℝ) :
    Bhargava.cosProduct (Multiset.map (fun i => |b i|) (univ : Finset ι).val) t =
      ∏ i, Real.cos (t * b i) := by
  unfold Bhargava.cosProduct
  rw [Multiset.map_map]
  apply Finset.prod_congr rfl
  intro i _
  change Real.cos (t * |b i|) = Real.cos (t * b i)
  rw [← Real.cos_abs (t * |b i|), ← Real.cos_abs (t * b i), abs_mul, abs_mul, abs_abs]

theorem Bhargava.fourier_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (t : ℝ) :
    ((2 : ℂ) ^ Fintype.card ι) * ↑(∏ i, Real.cos (t * b i)) =
      ∑ s : Finset ι, Complex.exp ((↑(t * (2 * (∑ i ∈ s, b i) - ∑ i, b i)) : ℂ) * Complex.I) := by
  calc
    _ = ∏ i, (2 : ℂ) * Complex.cos ↑(t * b i) := by
      rw [Finset.prod_mul_distrib]
      push_cast
      simp
    _ = ∑ s : Finset ι,
      (∏ i ∈ s, Complex.exp ((↑(t * b i) : ℂ) * Complex.I)) *
        ∏ i ∈ sᶜ, Complex.exp (-↑(t * b i) * Complex.I) := by
      simp_rw [Complex.two_cos]
      exact Fintype.prod_add _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      have htotal := Finset.sum_add_sum_compl s b
      push_cast
      simp only [← Finset.sum_mul, ← Finset.mul_sum, ← mul_neg]
      rw [Finset.sum_neg_distrib]
      have htotal' : (∑ i ∈ s, (b i : ℂ)) + (∑ i ∈ sᶜ, (b i : ℂ)) =
          ∑ i, (b i : ℂ) := by exact_mod_cast htotal
      rw [← htotal']
      ring
