import PeelD
import Criterion
import FreqArc
namespace GN53.Full.Peel
open Real Freq Filter Asymptotics Finset
noncomputable section

theorem plan_fields {B : ℕ} (hb : 1 ≤ B) :
    (∀ t : ℕ, 0 < (B+1)^t ∧ 0 ≤ D ((B+1)^t) ∧ Bound ((B+1)^t) (D ((B+1)^t))) ∧
    (fun t : ℕ => log (D ((B+1)^t))) =o[atTop] (fun t : ℕ => √(t:ℝ)) :=
  ⟨fun _ => ⟨by positivity,zero_le_one.trans (one_le_D _),bound_D _⟩,log_D (by omega)⟩

theorem target_moment {M B t j : ℕ} {η : ℝ} (hM : 0 < M)
    (ha : 0 ≤ B * (∑ k ∈ range j, target B t η k))
    (hd : 0 ≤ width B t η j) (hb : target B t η j < 1) (N h : ℕ) :
    Cond.Moment Cond.unit (Cond.arc B t η j) (width B t η j)
      (covBudget N M h (width B t η j) (D M)) N h := by
  have e : target B t η j - B * (∑ k ∈ range j, target B t η k) = width B t η j := by
    rw [target_step B t η j,add_sub_cancel_left]
  have hv := sub_nonneg.mp (e.symm ▸ hd : 0 ≤
    target B t η j - B * (∑ k ∈ range j, target B t η k))
  have hm := moment (bound_D M) (zero_le_one.trans (one_le_D M)) (sub_nonneg.mpr hv) hM
    (arc_pair ha hv hb) N h
  rw [e] at hm
  exact hm

theorem log_margin {B : ℕ} (hb : 1 ≤ B) (c : ℝ) :
    (fun t : ℕ => log (D ((B+1)^t)) + c * log (t:ℝ)) =o[atTop] (fun t : ℕ => √(t:ℝ)) := by
  have h : (fun t : ℕ => log (t:ℝ)) =o[atTop] (fun t : ℕ => √(t:ℝ)) := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  exact (plan_fields hb).2.add (h.const_mul_left c)

#print axioms plan_fields
#print axioms target_moment
#print axioms log_margin
end
end GN53.Full.Peel
