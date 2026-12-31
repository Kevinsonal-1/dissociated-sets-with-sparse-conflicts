import PeelBound
namespace GN53.Full.Peel
open Finset Real Freq Filter
noncomputable section

lemma count_small {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, 32 * √(Nat.primeCounting ⌊C*t⌋₊ : ℝ) ≤ a * √(t:ℝ) := by
  have ht : Tendsto (fun t : ℕ => C*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hC
  have hg := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (1024 * (log 4 + 1) * C / a^2))
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le
    (show (0:ℝ) < 1 by norm_num)),hg,ht.eventually (eventually_gt_atTop 1)] with t hp hu hv
  change 1024 * (log 4 + 1) * C / a^2 ≤ log (C*t) at hu
  have hl := log_pos hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg (32:ℝ))).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hu)
    (Nat.cast_nonneg (α := ℝ) t)]

lemma layers_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, 256 * ((Nat.log 2 t + 1 : ℕ):ℝ) ≤ a * √(t:ℝ) := by
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < a * log 2 / 512 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 2] with t ht ht'
  have hlt : (2:ℝ) ≤ t := by exact_mod_cast ht'
  have hpow : (2:ℝ)^Nat.log 2 t ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : t ≠ 0)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hl' := Real.log_le_log (by norm_num) hlt
  rw [Real.norm_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ t)),
    Real.norm_of_nonneg (by positivity),← Real.sqrt_eq_rpow] at ht
  apply le_of_mul_le_mul_left _ h2
  push_cast
  linarith only [ht,hl,hl']

#print axioms count_small
#print axioms layers_small
end
end GN53.Full.Peel
