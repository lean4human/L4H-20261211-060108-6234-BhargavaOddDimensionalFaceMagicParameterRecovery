import Mathlib

open Filter Set Multiset
open scoped Topology

noncomputable def Bhargava.cosProduct (s : Multiset ℝ) (t : ℝ) : ℝ :=
  (s.map fun x => Real.cos (t * x)).prod

theorem Bhargava.cosProduct_cons (x : ℝ) (s : Multiset ℝ) (t : ℝ) :
    Bhargava.cosProduct (x ::ₘ s) t = Real.cos (t * x) * Bhargava.cosProduct s t := by
  simp [Bhargava.cosProduct]

theorem Bhargava.cosProduct_analytic (s : Multiset ℝ) :
    AnalyticOnNhd ℝ (Bhargava.cosProduct s) Set.univ := by
  intro t _
  induction s using Multiset.induction_on with
  | empty =>
    have he : Bhargava.cosProduct 0 = (fun _ : ℝ => 1) := by
      funext u
      simp [Bhargava.cosProduct]
    rw [he]
    exact analyticAt_const
  | cons x s ih =>
    simp only [show Bhargava.cosProduct (x ::ₘ s) =
      fun u => Real.cos (u * x) * Bhargava.cosProduct s u by
      funext u
      exact Bhargava.cosProduct_cons x s u]
    exact (Real.analyticAt_cos.comp (analyticAt_id.fun_mul analyticAt_const)).fun_mul ih

theorem Bhargava.cosProduct_eq_zero_of_mem {s : Multiset ℝ} {x t : ℝ}
    (hx : x ∈ s) (hz : Real.cos (t * x) = 0) : Bhargava.cosProduct s t = 0 := by
  apply Multiset.prod_eq_zero_iff.mpr
  exact Multiset.mem_map.mpr ⟨x, hx, hz⟩

theorem Bhargava.le_some_of_cosProduct_eq {s r : Multiset ℝ} {x : ℝ}
    (hr : ∀ y ∈ r, 0 ≤ y) (h : ∀ t, Bhargava.cosProduct s t = Bhargava.cosProduct r t)
    (hx : x ∈ s) (hxpos : 0 < x) : ∃ y ∈ r, x ≤ y := by
  let t := (Real.pi / 2) / x
  have ht : 0 < t := div_pos (by positivity) hxpos
  have htx : t * x = Real.pi / 2 := div_mul_cancel₀ _ hxpos.ne'
  have hzero := Bhargava.cosProduct_eq_zero_of_mem hx
    (show Real.cos (t * x) = 0 by rw [htx, Real.cos_pi_div_two])
  rw [h t] at hzero
  obtain ⟨y, hy, hyzero⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hzero)
  refine ⟨y, hy, le_of_not_gt fun hylt => ?_⟩
  have hleft : -(Real.pi / 2) < t * y :=
    lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) (mul_nonneg ht.le (hr y hy))
  have hright : t * y < Real.pi / 2 := htx ▸ mul_lt_mul_of_pos_left hylt ht
  exact (Real.cos_pos_of_mem_Ioo ⟨hleft, hright⟩).ne' hyzero

theorem Bhargava.cancel_cosProduct (x : ℝ) (s r : Multiset ℝ)
    (h : ∀ t, Bhargava.cosProduct (x ::ₘ s) t = Bhargava.cosProduct (x ::ₘ r) t) :
    ∀ t, Bhargava.cosProduct s t = Bhargava.cosProduct r t := by
  have hc : ContinuousAt (fun t : ℝ => Real.cos (t * x)) 0 := by fun_prop
  have he : ∀ᶠ t : ℝ in 𝓝 0, Real.cos (t * x) ≠ 0 :=
    hc.eventually_ne (by simp)
  have hs : Bhargava.cosProduct s =ᶠ[𝓝 (0 : ℝ)] Bhargava.cosProduct r := by
    filter_upwards [he] with t ht
    exact mul_left_cancel₀ ht (by simpa only [Bhargava.cosProduct_cons] using h t)
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (Bhargava.cosProduct_analytic s) (Bhargava.cosProduct_analytic r) hs)

theorem Bhargava.eq_of_cosProduct_eq (s r : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (hr : ∀ x ∈ r, 0 ≤ x) (hc : s.card = r.card)
    (h : ∀ t, Bhargava.cosProduct s t = Bhargava.cosProduct r t) : s = r := by
  classical
  have aux (k : ℕ) : ∀ (s r : Multiset ℝ), s.card = k →
      (∀ x ∈ s, 0 ≤ x) → (∀ x ∈ r, 0 ≤ x) → s.card = r.card →
      (∀ t, Bhargava.cosProduct s t = Bhargava.cosProduct r t) → s = r := by
    induction k with
    | zero =>
      intro s r hk _ _ hc _
      have hrk : r.card = 0 := hc.symm.trans hk
      rw [Multiset.card_eq_zero.mp hk, Multiset.card_eq_zero.mp hrk]
    | succ k ih =>
      intro s r hk hs hr hc h
      by_cases hpos : ∃ x ∈ s, 0 < x
      · obtain ⟨z, hz, hzpos⟩ := hpos
        have hne : s.toFinset.Nonempty := ⟨z, Multiset.mem_toFinset.mpr hz⟩
        let x := s.toFinset.max' hne
        have hx : x ∈ s := Multiset.mem_toFinset.mp (s.toFinset.max'_mem hne)
        have hmax : ∀ y ∈ s, y ≤ x := fun y hy =>
          s.toFinset.le_max' y (Multiset.mem_toFinset.mpr hy)
        have hxpos : 0 < x := hzpos.trans_le (hmax z hz)
        obtain ⟨y, hy, hxy⟩ := Bhargava.le_some_of_cosProduct_eq hr h hx hxpos
        obtain ⟨w, hw, hyw⟩ :=
          Bhargava.le_some_of_cosProduct_eq hs (fun t => (h t).symm) hy (hxpos.trans_le hxy)
        have hyr : x ∈ r := (le_antisymm (hyw.trans (hmax w hw)) hxy) ▸ hy
        have hs' := Multiset.cons_erase hx
        have hr' := Multiset.cons_erase hyr
        have hcount : (s.erase x).card = k := by rw [Multiset.card_erase_of_mem hx, hk]; rfl
        have hcount' : (s.erase x).card = (r.erase x).card := by
          rw [Multiset.card_erase_of_mem hx, Multiset.card_erase_of_mem hyr, hc]
        have he := ih (s.erase x) (r.erase x) hcount
          (fun a ha => hs a (Multiset.mem_of_mem_erase ha))
          (fun a ha => hr a (Multiset.mem_of_mem_erase ha)) hcount'
          (Bhargava.cancel_cosProduct x (s.erase x) (r.erase x)
            (fun t => by rw [hs', hr']; exact h t))
        rw [← hs', ← hr', he]
      · have hs0 : ∀ y ∈ s, y = 0 := fun y hy =>
          le_antisymm (le_of_not_gt fun hgt => hpos ⟨y, hy, hgt⟩) (hs y hy)
        have hr0 : ∀ y ∈ r, y = 0 := by
          intro y hy
          refine le_antisymm (le_of_not_gt fun hypos => ?_) (hr y hy)
          obtain ⟨x, hx, hle⟩ :=
            Bhargava.le_some_of_cosProduct_eq hs (fun t => (h t).symm) hy hypos
          exact hypos.not_ge (hs0 x hx ▸ hle)
        rw [Multiset.eq_replicate_card.mpr hs0, Multiset.eq_replicate_card.mpr hr0, hc]
  exact aux s.card s r rfl hs hr hc h
