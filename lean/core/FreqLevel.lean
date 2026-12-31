import FreqSharp
namespace GN53.Full.Freq
noncomputable section
open Finset
open Real Filter Asymptotics
open scoped Topology

/-- A cutoff for any fixed polynomial loss of degree k. -/
def level (b k t : ℕ) : ℕ :=
  ⌈(log (best (b^t)) + ((k:ℝ)+1)*log t) / log (√(b:ℝ))⌉₊

variable {b : ℕ}

lemma base_log (hb : 1 < b) : 0 < log (√(b:ℝ)) := by
  rw [log_sqrt (by positivity)]
  exact half_pos (log_pos (by exact_mod_cast hb))

lemma level_bound (hb : 1 < b) (k t : ℕ) (ht : 0 < t) :
    (t:ℝ)^(k+1) * best (b^t) ≤ (√(b:ℝ))^(level b k t) := by
  have h := (div_le_iff₀ (base_log hb)).mp
    (show (log (best (b^t)) + ((k:ℝ)+1)*log t) / log (√(b:ℝ)) ≤ level b k t from Nat.le_ceil _)
  have hp := best_ge (pow_pos (by omega : 0 < b) t)
  have hd : 0 < best (b^t) := zero_lt_one.trans_le hp
  have hb' : 0 < b := by omega
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) hd.ne',log_pow,log_pow,Nat.cast_add,Nat.cast_one,add_comm]
  exact h

theorem level_small (hb : 1 < b) (k : ℕ) :
    (fun t : ℕ => (level b k t:ℝ)) =o[atTop] (fun t : ℕ => √(t:ℝ)) := by
  have h : (fun t : ℕ => log (t:ℝ)) =o[atTop] (fun t : ℕ => √(t:ℝ)) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  have h1 : (fun _ : ℕ => (1:ℝ)) =o[atTop] (fun t : ℕ => √(t:ℝ)) := by
    apply (isLittleO_one_left_iff ℝ).mpr
    simp only [Real.norm_of_nonneg (sqrt_nonneg _)]
    exact tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h2 := (((log_best_pow hb).add (h.const_mul_left ((k:ℝ)+1))).const_mul_left
    (log (√(b:ℝ)))⁻¹).add h1
  apply isLittleO_iff.mpr
  intro η hη
  filter_upwards [h2.bound hη,eventually_gt_atTop 0] with t ht hp
  have hd := log_nonneg (best_ge (pow_pos (by omega : 0 < b) t))
  have hl := log_nonneg (by exact_mod_cast hp : (1:ℝ) ≤ t)
  have hb' := base_log hb
  have he := Nat.ceil_lt_add_one (show 0 ≤ (log (best (b^t)) + ((k:ℝ)+1)*log t) /
      log (√(b:ℝ)) by positivity)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine le_trans ?_ ht
  exact (he.le.trans_eq (by rw [div_eq_mul_inv,mul_comm])).trans (le_abs_self _)

theorem level_decay (hb : 1 < b) (k : ℕ) :
    Tendsto (fun t : ℕ => (t:ℝ)^k * best (b^t) / (√(b:ℝ))^(level b k t)) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · apply Eventually.of_forall
    intro t
    have hd := zero_lt_one.trans_le (best_ge (pow_pos (by omega : 0 < b) t))
    positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hb' : 0 < b := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm,← pow_succ]
  exact level_bound hb k t ht

#print axioms level_bound
#print axioms level_small
#print axioms level_decay

end
end GN53.Full.Freq
