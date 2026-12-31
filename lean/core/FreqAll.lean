import FreqArc
import FreqCost
namespace GN53.Full.Freq
noncomputable section
open Finset
variable {ε u v η : ℝ} {M : ℕ}

/-- Finite second moment, including all signed translates. -/
theorem arc_moment (hM : 0 < M) (he : 0 < ε) (he' : ε ≤ 1)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) (N h : ℕ) :
    Cond.Moment Torus.unit (arcI u v) (v-u)
      (covBudget N M h (v-u) (cost M ε)) N h :=
  moment (elementary hM he he') (zero_le_one.trans (cost_ge hM he))
    (sub_nonneg.mpr huv) hM (arc_pair hu huv hv) N h

theorem target_moment (hM : 0 < M) (he : 0 < ε) (he' : ε ≤ 1) {B t j : ℕ}
    (ha : 0 ≤ B * (∑ k ∈ range j, target B t η k))
    (hd : 0 ≤ width B t η j) (hb : target B t η j < 1) (N h : ℕ) :
    Cond.Moment Cond.unit (Cond.arc B t η j) (width B t η j)
      (covBudget N M h (width B t η j) (cost M ε)) N h := by
  have e : target B t η j - B * (∑ k ∈ range j, target B t η k) = width B t η j := by
    rw [target_step B t η j,add_sub_cancel_left]
  have hm := arc_moment hM he he' ha (sub_nonneg.mp (e.symm ▸ hd : 0 ≤
    target B t η j - B * (∑ k ∈ range j, target B t η k))) hb N h
  rw [e] at hm
  exact hm

lemma log_cost (hM : 0 < M) (he : 0 < ε) :
    Real.log (cost M ε) = ε * Real.log M + ∑ p ∈ primes M ε, Real.log (price M ε p) := by
  have hprice (p) (hp : p ∈ primes M ε) : 0 < price M ε p :=
    zero_lt_one.trans_le (price_ge he (mem_filter.mp hp).2)
  unfold cost
  rw [Real.log_mul (by positivity) (prod_pos hprice).ne',Real.log_rpow (by positivity),
    Real.log_prod (fun p hp => (hprice p hp).ne')]

#print axioms target_moment
#print axioms log_cost
end
end GN53.Full.Freq
