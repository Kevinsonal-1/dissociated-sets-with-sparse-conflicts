import SieveTail
namespace GN53.Full.Sieve
noncomputable section
open Filter Real
set_option maxHeartbeats 2200000
variable {B t : ℕ}

def splitAt (t : ℕ) := ⌊√(t:ℝ)/16⌋₊
def coeff (B : ℕ) := log (radix B)/64

theorem split_size (t : ℕ) : splitAt t ≤ t ∧ 256*(splitAt t:ℝ)^2 ≤ (t:ℝ) := by
  have h : (splitAt t:ℝ) ≤ √(t:ℝ)/16 := Nat.floor_le (by positivity)
  have d : 256*(splitAt t:ℝ)^2 ≤ (t:ℝ) := by
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) t),
      pow_le_pow_left₀ (by positivity) h 2]
  refine ⟨?_,d⟩
  have d' : 256*(splitAt t)^2 ≤ t := by exact_mod_cast d
  nlinarith

lemma coeff_pos (hb : 1 ≤ B) : 0 < coeff B := div_pos (log_pos (radix_gt hb)) (by norm_num)

theorem exp_room (hb : 1 ≤ B) (F : ℕ) :
    ∀ᶠ t : ℕ in atTop, price B F * (t:ℝ)^36 * exp (coeff B * √(t:ℝ)) ≤
      radix B ^ splitAt t := by
  have hc := coeff_pos hb
  have hlog := log_pos (radix_gt hb)
  have hp : 0 < price B F := by unfold price; have := eps_pos B F; positivity
  have hs : Tendsto (fun t : ℕ => √(t:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < coeff B/36 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo,
    hs.eventually (eventually_ge_atTop ((log (price B F) + log (radix B))/coeff B)),
    eventually_ge_atTop 1] with t hl ht ht'
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have ht0 : (0:ℝ) < t := by linarith
  rw [Real.norm_of_nonneg (log_nonneg ht1),Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hl
  have hr : 0 < radix B := zero_lt_one.trans (radix_gt hb)
  have hs' : √(t:ℝ)/16 < (splitAt t:ℝ)+1 := Nat.lt_floor_add_one _
  have hu := mul_lt_mul_of_pos_right hs' hlog
  have hv := (div_le_iff₀ hc).mp ht
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_mul hp.ne' (by positivity),log_pow,log_pow,log_exp]
  unfold coeff at *
  linarith only [hl,hu,hv,mul_nonneg (Real.sqrt_nonneg (t:ℝ)) hlog.le]

#print axioms split_size
#print axioms exp_room
end
end GN53.Full.Sieve
