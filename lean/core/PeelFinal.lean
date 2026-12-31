import PeelGrowth
namespace GN53.Full.Peel
open Real Freq Filter
noncomputable section

/-- For every prescribed positive coefficient, the same coefficient works
uniformly for all sets of at most B^t distinct positive integers, eventually. -/
theorem eventual_bound {B : ℕ} (hb : 1 < B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, Bound (B^t) (exp (η * √(t:ℝ))) := by
  have hb' : (1:ℝ) < B := by exact_mod_cast hb
  have hlog := Real.log_pos hb'
  let a := η / 4
  let d := a / log B
  let C := 4096 / d^2
  let D := exp (512 / (a*d)) * C
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < C := by unfold C; positivity
  have hcd : C < D := lt_mul_of_one_lt_left hc (Real.one_lt_exp_iff.mpr (by positivity))
  have hD := hc.trans hcd
  have hu : Tendsto (fun t : ℕ => C*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [count_small hD ha,layers_small ha,hu.eventually (eventually_ge_atTop (B:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d^2)),eventually_gt_atTop 0]
      with t hcount hk hbase ht ht'
  have htp : (0:ℝ) < t := by exact_mod_cast ht'
  have hrs := mul_lt_mul_of_pos_right hcd htp
  have hcr : 1 ≤ C * t := hb'.le.trans hbase
  have hds := hcr.trans hrs.le
  have hsq := Real.sq_sqrt htp.le
  have hrt := Real.sqrt_pos.mpr htp
  have h1 : d / √(t:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hrt,one_mul]
    exact le_of_sq_le_sq (le_trans ht hsq.ge) hrt.le
  have h2 : 4096 ≤ (d / √(t:ℝ))^2 * (C*t) := by
    rw [div_pow,hsq]
    unfold C
    exact le_of_eq (by field_simp)
  have h3 : C * t * ((B^t:ℕ):ℝ) ≤ (D*t) ^ (2^(Nat.log 2 t + 1) : ℕ) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ D*t * (D*t)^t := mul_le_mul hrs.le
          (pow_le_pow_left₀ (by positivity) (le_trans hbase hrs.le) _) (by positivity) (by positivity)
      _ = (D*t)^(t+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hds (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t)
  have h := explicit_bound (pow_pos (by omega : 0 < B) t) (div_pos hd hrt)
    h1 h2 hcr hrs h3
  have first : d / √(t:ℝ) * log ((B^t:ℕ):ℝ) = a * √(t:ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    unfold d
    field_simp [hlog.ne']
    nlinarith
  have last : 512 / (d / √(t:ℝ) * log (D*t/(C*t))) = a * √(t:ℝ) := by
    have e : D*t/(C*t) = exp (512 / (a*d)) := by
      unfold D
      rw [mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
    rw [e,Real.log_exp]
    field_simp
  intro s hp hm
  refine (h s hp hm).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  unfold loss
  rw [first,last,show η = 4*a by unfold a; ring]
  linarith only [hcount,hk]

#print axioms eventual_bound
end
end GN53.Full.Peel
