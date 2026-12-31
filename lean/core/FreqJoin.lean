import FreqCompare
import FreqSmall
import FreqRecip
namespace GN53.Full.Freq
noncomputable section
open Finset
open Real Filter Asymptotics
open scoped Topology

def low (M : ℕ) (P : ℝ) := (Peel.primes M P).filter fun p : ℕ => (p:ℝ) ≤ P*log P
def high (M : ℕ) (P : ℝ) := (Peel.primes M P).filter fun p : ℕ => ¬ (p:ℝ) ≤ P*log P

def lowSum (M : ℕ) (P : ℝ) := ∑ p ∈ low M P, rate p
def midSum (M : ℕ) (P : ℝ) := ∑ p ∈ high M P, 1/(p:ℝ)
def highSum (M : ℕ) (P : ℝ) := ∑ p ∈ high M P, 1/((p:ℝ)*log (p/P))

lemma budget_eq (M : ℕ) (ε P : ℝ) :
    Peel.budget M ε P (P*log P) = ε * log M + (16*lowSum M P +
      (64*midSum M P + (64/ε)*highSum M P)) := by
  unfold Peel.budget lowSum midSum highSum low high
  rw [← sum_filter_add_sum_filter_not (Peel.primes M P) (fun p : ℕ => (p:ℝ) ≤ P*log P)]
  simp only [mul_sum]
  apply congrArg ((ε * log M) + ·)
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun p hp => by rw [Peel.weight,ite_eq_left (mem_filter.mp hp).2]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p hp => by
    rw [Peel.weight,ite_eq_right (mem_filter.mp hp).2]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring

variable {C : ℝ}
lemma low_along {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) :
    Tendsto (fun M => lowSum M (R M) / √(R M)) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp hr
  have h := Real.tendsto_sqrt_atTop
  have t := (((tendsto_const_nhds (x := (2:ℝ))).div_atTop (h.comp (h.comp hr))).add
      ((tendsto_const_nhds (x := (12:ℝ))).div_atTop hl)).add
      ((tendsto_const_nhds (x := (8:ℝ))).div_atTop (h.comp hl))
  rw [zero_add,zero_add] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · exact Eventually.of_forall fun M => div_nonneg (sum_nonneg fun _ _ => by unfold rate; positivity)
      (sqrt_nonneg _)
  filter_upwards [hr.eventually (eventually_ge_atTop 2), hl.eventually (eventually_gt_atTop 1)]
    with M hM hp
  exact small_estimate hM hp (s := low M (R M)) (fun p hmem =>
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hmem).1).2,(mem_filter.mp hmem).2⟩)

lemma high_along {R : ℕ → ℝ} (hr : Tendsto R atTop atTop) :
    Tendsto (fun M => highSum M (R M)) atTop (𝓝 0) := by
  have hl := Real.tendsto_log_atTop.comp hr
  have t := ((tendsto_const_nhds (x := (7:ℝ))).div_atTop (Real.tendsto_log_atTop.comp hl)).add
    ((tendsto_const_nhds (x := (12:ℝ))).div_atTop hl)
  rw [zero_add] at t
  have hs (M : ℕ) (p) (hp : p ∈ high M (R M)) : Nat.Prime p ∧ R M * log (R M) < p :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2,lt_of_not_ge (mem_filter.mp hp).2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards [hr.eventually (eventually_gt_atTop 0),hl.eventually (eventually_gt_atTop 1)]
      with M hm hp
    refine sum_nonneg fun p hmem => ?_
    have hp' : 1 < log (R M) := hp
    have hlog := log_pos ((one_lt_div hm).mpr ((lt_mul_of_one_lt_right hm hp').trans (hs M p hmem).2))
    positivity
  filter_upwards [hr.eventually (eventually_ge_atTop 2),hl.eventually (eventually_gt_atTop 1)]
    with M hm hp
  exact tail_estimate hm hp (hs M)

lemma mid_along (hc : 0 < C) :
    Tendsto (fun M : ℕ => midSum M (C * log M) / √(log M)) atTop (𝓝 0) := by
  apply recip_limit hc (fun M => high M (C * log M))
  filter_upwards [eventually_ge_atTop 2] with M hm
  intro p hp
  have hh := Nat.mem_primesLE.mp (mem_filter.mp hp).1
  have hx := log_pos_nat hm
  exact ⟨hh.2,(Nat.le_floor_iff (by positivity)).mp hh.1⟩

#print axioms budget_eq
#print axioms mid_along
variable {c : ℝ}

lemma budget_limit (hc : 0 < c) (hC : 0 < C) :
    Tendsto (fun M : ℕ =>
      Peel.budget M (c / √(log M)) (C*log M) (C*log M * log (C*log M)) / √(log M))
      atTop (𝓝 c) := by
  let R := fun M : ℕ => C*log M
  have hr : Tendsto R atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hC
  have ha := (low_along hr).const_mul (16 * √C)
  have hb := (mid_along hC).const_mul 64
  have hd := (high_along hr).const_mul (64/c)
  have h := (tendsto_const_nhds (x := c)).add (ha.add (hb.add hd))
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hm
  have hp := log_pos_nat hm
  have h1 : c / √(log M) * log M / √(log M) = c := by
    rw [div_mul_eq_mul_div,div_div,← sq,sq_sqrt hp.le]
    exact mul_div_cancel_right₀ _ hp.ne'
  rw [budget_eq,add_div,h1,add_div,add_div]
  unfold R
  rw [sqrt_mul hC.le]
  field_simp

theorem log_best_abel :
    (fun M : ℕ => log (best M)) =o[atTop] (fun M : ℕ => √(log M)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro η hη
  let c := η / 2
  let C := 4096 / c^2
  have hc : 0 < c := by unfold c; positivity
  have hC : 0 < C := by unfold C; positivity
  have ht : Tendsto (fun M : ℕ => log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun M : ℕ => C*log M) atTop atTop := ht.const_mul_atTop hC
  have h := (budget_limit hc hC).eventually (gt_mem_nhds (show c < η by unfold c; linarith))
  filter_upwards [h,eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop (c^2)),
    (Real.tendsto_log_atTop.comp hr).eventually (eventually_ge_atTop 1)] with M hb hm ht' hr'
  have hp := log_pos_nat hm
  have hM : 0 < M := by omega
  have hu : c / √(log M) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    exact le_of_sq_le_sq (ht'.trans (sq_sqrt hp.le).ge) (by positivity)
  have he : 4096 ≤ (c / √(log M))^2 * (C*log M) := by
    rw [div_pow,sq_sqrt hp.le]
    unfold C
    exact le_of_eq (by field_simp)
  have hs : C*log M ≤ C*log M * log (C*log M) :=
    le_mul_of_one_le_right (by positivity) hr'
  rw [Real.norm_of_nonneg (log_nonneg (best_ge hM)),Real.norm_of_nonneg (sqrt_nonneg _)]
  exact (log_best_budget hM (by positivity) hu he (by positivity) hs).trans
    ((div_lt_iff₀ (by positivity : 0 < √(log M))).mp hb).le

#print axioms budget_limit
#print axioms log_best_abel

end
end GN53.Full.Freq
