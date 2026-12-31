import FreqTail
import PeelTail
namespace GN53.Full.Freq
noncomputable section
open Finset
open Real Filter Asymptotics
open scoped Topology
variable {s : Finset ℕ} {P : ℝ}

lemma small_low (P : ℝ) (hs : ∀ p ∈ s, Nat.Prime p ∧ (p:ℝ) ≤ √P) :
    ∑ p ∈ s, rate p ≤ 2 * √(√P) := by
  have hsub : s ⊆ Icc 1 ⌊√P⌋₊ :=
    fun p hp => mem_Icc.mpr ⟨(hs p hp).1.pos,Nat.le_floor (hs p hp).2⟩
  have hc : s.card ≤ ⌊√P⌋₊ := by simpa using card_le_card hsub
  exact (Peel.roots s (fun p hp => (hs p hp).1.pos)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ((Nat.le_floor_iff (by positivity)).mp hc)) (by norm_num))

lemma small_high (hP : 2 ≤ P) (hl : 1 < log P)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ √P < (p:ℝ) ∧ (p:ℝ) ≤ P*log P) :
    ∑ p ∈ s, rate p ≤ (6 + 4 * √(P*log P))*2/log P := by
  have hp : 0 < P := by linarith
  have hl' : 0 < log P := by linarith
  have hn : 2 ≤ ⌊P*log P⌋₊ := Nat.le_floor (by push_cast; nlinarith)
  have h := sum_log_sqrt (s := s) hn (fun p hp => ⟨(hs p hp).1,Nat.le_floor (hs p hp).2.2⟩)
  apply (le_div_iff₀ hl').mpr
  rw [sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (Nat.floor_le (mul_nonneg hp.le hl'.le))) (by norm_num)))) (by norm_num : (0:ℝ) ≤ 2))
  rw [sum_mul]
  refine sum_le_sum fun p hmem => ?_
  have hlog := log_le_log (by positivity) (hs p hmem).2.1.le
  rw [log_sqrt hp.le] at hlog
  unfold rate
  linarith only [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / √(p:ℝ))]

lemma small_estimate (hP : 2 ≤ P) (hl : 1 < log P)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ (p:ℝ) ≤ P*log P) :
    (∑ p ∈ s, rate p) / √P ≤ 2/√(√P) + 12/log P + 8/√(log P) := by
  have hp : 1 ≤ P := by linarith
  have hp' : 0 < P := by linarith
  have hl' : 0 < log P := by linarith
  have hn : 1 ≤ √P := Real.one_le_sqrt.mpr hp
  have hlow := small_low P (s := s.filter (fun p => (p:ℝ) ≤ √P))
    (fun p h => ⟨(hs p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have hhigh := small_high hP hl (s := s.filter (fun p => ¬ (p:ℝ) ≤ √P))
    (fun p h => ⟨(hs p (mem_filter.mp h).1).1,lt_of_not_ge (mem_filter.mp h).2,
      (hs p (mem_filter.mp h).1).2⟩)
  rw [← sum_filter_add_sum_filter_not s (fun p => (p:ℝ) ≤ √P)]
  refine (div_le_div_of_nonneg_right (add_le_add hlow hhigh) (sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_mul hp'.le,add_div,add_assoc]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_sqrt (sqrt_nonneg P)]
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hn (sqrt_nonneg (log P)),
      congrArg (fun a => √P*a) (sq_sqrt hl'.le)]

theorem small_limit (S : ℝ → Finset ℕ)
    (hs : ∀ᶠ P : ℝ in atTop, ∀ p ∈ S P, p.Prime ∧ (p:ℝ) ≤ P * log P) :
    Tendsto (fun P => (∑ p ∈ S P, 1 / √(p:ℝ)) / √P) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop
  have hr := Real.tendsto_sqrt_atTop
  have h1 := (tendsto_const_nhds (x := (2:ℝ))).div_atTop (hr.comp hr)
  have h2 := (tendsto_const_nhds (x := (12:ℝ))).div_atTop hl
  have h3 := (tendsto_const_nhds (x := (8:ℝ))).div_atTop (hr.comp hl)
  have h := (h1.add h2).add h3
  rw [zero_add,zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · exact Filter.Eventually.of_forall fun P => div_nonneg (sum_nonneg fun _ _ => by positivity)
      (sqrt_nonneg _)
  · filter_upwards [hs,eventually_ge_atTop 2,hl.eventually (eventually_gt_atTop 1)] with P hS hP hp
    exact small_estimate hP hp hS

#print axioms small_limit

end
end GN53.Full.Freq
