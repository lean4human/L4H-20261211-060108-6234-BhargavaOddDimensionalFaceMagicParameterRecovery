import Mathlib

open Finset Multiset
open scoped BigOperators

theorem Bhargava.one_negative_reconstruction {ι : Type*} [Fintype ι] (b : ι → ℝ)
    (hu : ∀ i j, b i < 0 → b j < 0 → i = j) :
    let a := Multiset.map (fun i => |b i|) (Finset.univ : Finset ι).val
    let s := Multiset.map b (Finset.univ : Finset ι).val
    s = if a.sum = s.sum then a
      else ((s.sum - a.sum) / 2) ::ₘ a.erase ((a.sum - s.sum) / 2) := by
  classical
  dsimp only
  by_cases h : ∃ i, b i < 0
  · obtain ⟨i, hi⟩ := h
    let u : Finset ι := Finset.univ.erase i
    have hiu : i ∉ u := by simp [u]
    have huniv : insert i u = univ := Finset.insert_erase (mem_univ i)
    let r := Multiset.map b u.val
    have hrs : Multiset.map b (Finset.univ : Finset ι).val = b i ::ₘ r := by
      have hv := congrArg Finset.val huniv
      rw [Finset.insert_val_of_notMem hiu] at hv
      rw [← hv, Multiset.map_cons]
    have hra : Multiset.map (fun j => |b j|) (Finset.univ : Finset ι).val = (-b i) ::ₘ r := by
      have hv := congrArg Finset.val huniv
      rw [Finset.insert_val_of_notMem hiu] at hv
      rw [← hv, Multiset.map_cons, abs_of_neg hi]
      congr 1
      refine Multiset.map_congr rfl fun j hj => abs_of_nonneg ?_
      exact le_of_not_gt fun hneg => hiu ((hu j i hneg hi) ▸ hj)
    rw [hrs, hra]
    simp only [Multiset.sum_cons]
    have hne : -b i + r.sum ≠ b i + r.sum := by linarith
    rw [ite_eq_right hne]
    have h₁ : (b i + r.sum - (-b i + r.sum)) / 2 = b i := by ring
    have h₂ : (-b i + r.sum - (b i + r.sum)) / 2 = -b i := by ring
    rw [h₁, h₂, Multiset.erase_cons_head]
  · have he : Multiset.map (fun i => |b i|) (Finset.univ : Finset ι).val =
        Multiset.map b (Finset.univ : Finset ι).val :=
      Multiset.map_congr rfl fun i _ => abs_of_nonneg (le_of_not_gt fun hi => h ⟨i, hi⟩)
    simp [he]

theorem Bhargava.perm_of_equal_parameter_multisets {ι : Type*} [Fintype ι] (b c : ι → ℝ)
    (h : Multiset.map b (Finset.univ : Finset ι).val =
      Multiset.map c (Finset.univ : Finset ι).val) :
    ∃ σ : Equiv.Perm ι, ∀ i, b i = c (σ i) := by
  classical
  have hfiber (f : ι → ℝ) (x : ℝ) :
      Fintype.card {i // f i = x} = (Multiset.map f (Finset.univ : Finset ι).val).count x := by
    rw [Fintype.card_subtype, Multiset.count_map]
    simp only [eq_comm (a := x)]
    rfl
  let e (x : ℝ) : {i // b i = x} ≃ {i // c i = x} :=
    Fintype.equivOfCardEq (by rw [hfiber b, hfiber c, h])
  exact ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem Bhargava.recover_signs {ι : Type*} [Fintype ι] (b c : ι → ℝ)
    (hb : ∀ i j, b i < 0 → b j < 0 → i = j) (hc : ∀ i j, c i < 0 → c j < 0 → i = j)
    (hs : (∑ i, b i) = ∑ i, c i)
    (ha : Multiset.map (fun i => |b i|) (Finset.univ : Finset ι).val =
      Multiset.map (fun i => |c i|) (Finset.univ : Finset ι).val) :
    ∃ σ : Equiv.Perm ι, ∀ i, b i = c (σ i) := by
  apply Bhargava.perm_of_equal_parameter_multisets
  refine (Bhargava.one_negative_reconstruction b hb).trans ?_
  refine Eq.trans ?_ (Bhargava.one_negative_reconstruction c hc).symm
  rw [ha]
  have ht : (Multiset.map b (Finset.univ : Finset ι).val).sum =
      (Multiset.map c (Finset.univ : Finset ι).val).sum := hs
  rw [ht]
