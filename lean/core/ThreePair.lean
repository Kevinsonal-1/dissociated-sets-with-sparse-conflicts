import Linear
open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 2600000

lemma sep_two {x y : ℝ} (hx : 2 ≤ x) (hg : 1 ≤ y-x) (hu : 1 ≤ 2*x-y) :
    Sep 2 {x,y} := by
  have ne : x ≠ y := by linarith
  intro c hc hn
  have h0 : c x ≠ 0 ∨ c y ≠ 0 := by simpa using hn
  have cx : -2 ≤ c x ∧ c x ≤ 2 := by simpa using abs_le.mp (hc x (by simp))
  have cy : -2 ≤ c y ∧ c y ≤ 2 := by simpa using abs_le.mp (hc y (by simp))
  rw [sum_insert (by simp [ne]),sum_singleton]
  by_contra! lt
  obtain ⟨hl,hr⟩ := abs_lt.mp lt
  generalize c x = i at cx h0 hl hr
  generalize c y = j at cy h0 hl hr
  obtain ⟨il,iu⟩ := cx
  obtain ⟨jl,ju⟩ := cy
  interval_cases i <;> interval_cases j <;> norm_num at h0 <;> norm_num at hl <;> norm_num at hr <;> linarith

lemma ternary_pairs {Q N D} (ins : Instance Q N D) {a b : ℝ}
    (lo : ∀ x ∈ Q, a ≤ x) (hi : ∀ x ∈ Q, x ≤ b) (ha : a ∈ Q) (hb : b ∈ Q)
    {s : Finset ℝ} (sub : s ⊆ Q) (omitPair : a ∉ s ∨ b ∉ s) : pairsOK 2 s := by
  obtain ⟨X,hX,band⟩ := ins.band
  have key : ∀ x ∈ s, ∀ y ∈ s, x < y → Sep 2 {x,y} := by
    intro x hx y hy hxy
    have hxq := sub hx
    have hyq := sub hy
    have g := ins.dist y hyq x hxq hxy.ne'
    rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at g
    refine sep_two (hX.trans (band x hxq).1) g ?_
    rcases omitPair with h|h
    · have w := ins.dist x hxq a ha (by rintro rfl; contradiction)
      rw [abs_of_nonneg (sub_nonneg.mpr (lo x hxq))] at w
      linarith [(band a ha).1,(band y hyq).2]
    · have w := ins.dist b hb y hyq (by rintro rfl; contradiction)
      rw [abs_of_nonneg (sub_nonneg.mpr (hi y hyq))] at w
      linarith [(band x hxq).1,(band b hb).2]
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · exact key x hx y hy h
  · simp only [insert_eq_of_mem (mem_singleton_self x)]
    intro c _ hn
    have hz : c x ≠ 0 := by simpa using hn
    have hc : (1:ℝ) ≤ |(c x:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |c x| by have ht := abs_pos.mpr hz; omega)
    rw [sum_singleton,abs_mul]
    exact one_le_mul_of_one_le_of_one_le hc (by linarith [le_abs_self x,(band x (sub hx)).1])
  · rw [pair_comm]
    exact key y hy x hx h

#print axioms ternary_pairs
end
end GN53.Full
