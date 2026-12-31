import FreqAbel
namespace GN53.Full.Freq
noncomputable section
open Finset
open Real Filter Asymptotics
open scoped Topology

lemma log_div_sqrt :
    Tendsto (fun x : ℝ => log x / √x) atTop (𝓝 0) := by
  simp_rw [Real.sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero

theorem recip_limit {C : ℝ} (hc : 0 < C) (S : ℕ → Finset ℕ)
    (hs : ∀ᶠ M : ℕ in atTop, ∀ p ∈ S M, p.Prime ∧ (p:ℝ) ≤ C * log M * M) :
    Tendsto (fun M => (∑ p ∈ S M, 1 / (p:ℝ)) / √(log M)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun M : ℕ => log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K := 2 * (3*(1/(2*log 2)) + log 2 - log (log 2))
  have h1 := (tendsto_const_nhds (x := K)).div_atTop (Real.tendsto_sqrt_atTop.comp hlog)
  have h2 := (log_div_sqrt.comp hlog).const_mul (2:ℝ)
  have ht := h1.add h2
  rw [mul_zero,zero_add] at ht
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound
    (show 0 < 1/C by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · exact Filter.Eventually.of_forall fun M =>
      div_nonneg (sum_nonneg fun _ _ => by positivity) (sqrt_nonneg _)
  filter_upwards [hs,eventually_ge_atTop 2,tendsto_natCast_atTop_atTop.eventually h] with M hS hM hh
  have hm : (1:ℝ) < M := by exact_mod_cast hM
  have hp := log_pos hm
  rw [Real.norm_of_nonneg hp.le,Real.rpow_one,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,one_mul,le_div_iff₀ hc] at hh
  have hg := sum_recip (s := S M) (n := M^2) (by nlinarith) (by
    intro p hmem
    obtain ⟨hpp,hp'⟩ := hS p hmem
    refine ⟨hpp,?_⟩
    have hpm : (p:ℝ) ≤ (M:ℝ)^2 := by
      apply hp'.trans
      rw [sq,mul_comm C]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    exact_mod_cast hpm)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hp.ne'] at hg
  refine (div_le_div_of_nonneg_right hg (sqrt_nonneg _)).trans_eq ?_
  change _ = K / √(log M) + 2 * (log (log M) / √(log M))
  unfold K
  ring

#print axioms recip_limit
end
end GN53.Full.Freq
