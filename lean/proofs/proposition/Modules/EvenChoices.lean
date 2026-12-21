import Mathlib

open Finset
open scoped BigOperators symmDiff

def Bhargava.evenChoices (n : ℕ) : Finset (Finset (Option (Fin n))) :=
  univ.filter fun s => Even s.eraseNone.card

theorem Bhargava.mem_evenChoices {n : ℕ} {s : Finset (Option (Fin n))} :
    s ∈ Bhargava.evenChoices n ↔ Even s.eraseNone.card := by
  simp [Bhargava.evenChoices]

theorem Bhargava.eraseNone_compl {n : ℕ} (s : Finset (Option (Fin n))) :
    sᶜ.eraseNone = s.eraseNoneᶜ := by
  ext i
  simp

theorem Bhargava.even_compl_iff {n : ℕ} (hn : Odd n) (s : Finset (Option (Fin n))) :
    Even sᶜ.eraseNone.card ↔ ¬ Even s.eraseNone.card := by
  have hle : s.eraseNone.card ≤ n := by simpa using s.eraseNone.card_le_univ
  rw [Bhargava.eraseNone_compl, Finset.card_compl, Fintype.card_fin, Nat.even_sub hle]
  simp [Nat.not_even_iff_odd.mpr hn]

theorem Bhargava.sum_all_subsets {n : ℕ} (hn : Odd n) {A : Type*} [AddCommMonoid A]
    (f : Finset (Option (Fin n)) → A) :
    (∑ s, f s) = ∑ s ∈ Bhargava.evenChoices n, (f s + f sᶜ) := by
  rw [Finset.sum_add_distrib]
  refine (Finset.sum_filter_add_sum_filter_not univ
    (fun s : Finset (Option (Fin n)) => Even s.eraseNone.card) f).symm.trans ?_
  congr 1
  refine Finset.sum_bij (fun s _ => sᶜ) ?_ ?_ ?_ ?_
  · intro s hs
    exact Bhargava.mem_evenChoices.mpr ((Bhargava.even_compl_iff hn s).mpr (mem_filter.mp hs).2)
  · intro s _ r _ h
    simpa using congrArg compl h
  · intro r hr
    exact ⟨rᶜ, mem_filter.mpr ⟨mem_univ _, fun h => (Bhargava.even_compl_iff hn r).mp h
      (Bhargava.mem_evenChoices.mp hr)⟩, compl_compl r⟩
  · intro s _
    rw [compl_compl]

theorem Bhargava.card_evenChoices {n : ℕ} (hn : Odd n) :
    (Bhargava.evenChoices n).card = 2 ^ n := by
  have h := Bhargava.sum_all_subsets hn (fun _ => (1 : ℕ))
  simp [Fintype.card_finset, pow_succ, Nat.mul_comm] at h
  omega

theorem Bhargava.eraseNone_symmDiff {α : Type*} [DecidableEq α] (s r : Finset (Option α)) :
    (s ∆ r).eraseNone = s.eraseNone ∆ r.eraseNone := by
  ext i
  simp [Finset.mem_symmDiff]

theorem Bhargava.even_symmDiff {α : Type*} [DecidableEq α] (s r : Finset α)
    (hs : Even s.card) (hr : Even r.card) : Even (s ∆ r).card := by
  have hd : Disjoint (s \ r) (r \ s) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have hcard : (s ∆ r).card = (s \ r).card + (r \ s).card := by
    rw [Finset.symmDiff_def, Finset.card_union_of_disjoint hd]
  have hs' := Finset.card_sdiff_add_card_inter s r
  have hr' := Finset.card_sdiff_add_card_inter r s
  rw [Finset.inter_comm r s] at hr'
  rw [Nat.even_iff] at hs hr ⊢
  omega

theorem Bhargava.exists_even_mask {n : ℕ} (hn : 3 ≤ n) (i : Option (Fin n)) :
    ∃ m : Finset (Option (Fin n)), i ∈ m ∧ Even m.eraseNone.card := by
  cases i with
  | none => exact ⟨{none}, by simp, by simp⟩
  | some i =>
    let : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using
      (show 1 < n by omega))
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨{some i, some j}, by simp, ?_⟩
    have he : ({some i, some j} : Finset (Option (Fin n))).eraseNone = {i, j} := by
      ext x
      simp
    rw [he, Finset.card_pair hj.symm]
    decide

theorem Bhargava.twice_count_coord {n : ℕ} (hn : 3 ≤ n) (i : Option (Fin n)) :
    2 * ((Bhargava.evenChoices n).filter fun s => i ∈ s).card =
      (Bhargava.evenChoices n).card := by
  obtain ⟨m, hi, hm⟩ := Bhargava.exists_even_mask hn i
  have hpar (s : Finset (Option (Fin n))) (hs : s ∈ Bhargava.evenChoices n) :
      s ∆ m ∈ Bhargava.evenChoices n := by
    apply Bhargava.mem_evenChoices.mpr
    rw [Bhargava.eraseNone_symmDiff]
    exact Bhargava.even_symmDiff _ _ (Bhargava.mem_evenChoices.mp hs) hm
  have hflip (s : Finset (Option (Fin n))) : i ∈ s ∆ m ↔ i ∉ s := by
    simp [Finset.mem_symmDiff, hi]
  have hcard : ((Bhargava.evenChoices n).filter fun s => i ∈ s).card =
      ((Bhargava.evenChoices n).filter fun s => i ∉ s).card := by
    suffices hs : (∑ _s ∈ (Bhargava.evenChoices n).filter (fun s => i ∈ s), (1 : ℕ)) =
        ∑ _s ∈ (Bhargava.evenChoices n).filter (fun s => i ∉ s), (1 : ℕ) by
      simpa using hs
    refine Finset.sum_bij (fun s _ => s ∆ m) ?_ ?_ ?_ (by simp)
    · intro s hs
      obtain ⟨hw, hmemb⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hpar s hw, fun h => (hflip s).mp h hmemb⟩
    · intro s _ r _ h
      simpa only [symmDiff_symmDiff_cancel_right] using congrArg (fun u => u ∆ m) h
    · intro r hr
      obtain ⟨hw, hmemb⟩ := mem_filter.mp hr
      exact ⟨r ∆ m, mem_filter.mpr ⟨hpar r hw, (hflip r).mpr hmemb⟩,
        symmDiff_symmDiff_cancel_right m r⟩
  have hadd := Finset.card_filter_add_card_filter_not
    (s := Bhargava.evenChoices n) (fun s => i ∈ s)
  omega

theorem Bhargava.sum_evenChoices {n : ℕ} (hn : 3 ≤ n) (b : Option (Fin n) → ℝ) :
    2 * (∑ s ∈ Bhargava.evenChoices n, ∑ i ∈ s, b i) =
      (Bhargava.evenChoices n).card * (∑ i, b i) := by
  classical
  calc
    _ = 2 * (∑ s ∈ Bhargava.evenChoices n, ∑ i, if i ∈ s then b i else 0) := by
      congr 1
      apply Finset.sum_congr rfl
      intro s _
      rw [← Finset.sum_filter]
      simp
    _ = ∑ i, 2 * (∑ s ∈ Bhargava.evenChoices n, if i ∈ s then b i else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      congr 1
      exact_mod_cast Bhargava.twice_count_coord hn i
