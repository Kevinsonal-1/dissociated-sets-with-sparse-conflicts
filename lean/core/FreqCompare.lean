import FreqBest
import PeelPlan
namespace GN53.Full.Freq
noncomputable section
open Finset
/- Comparison with the independent Peel team's dyadic bound.
The finite product in FreqBest is fixed, so an estimate on the infimum
over arbitrary admissible constants would not suffice. -/
open Real Filter Asymptotics
variable {ε R S : ℝ} {M p k : ℕ}

lemma log_price_le (he : 0 < ε) (hR : 4096 ≤ ε^2 * R) (hr : 0 < R)
    (hs : R ≤ S) (hp : p.Prime) :
    log (price M ε p) ≤ Peel.weight ε R S p := by
  have hpp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h1 : 0 < price M ε p := zero_lt_one.trans_le (price_ge he hp)
  refine (log_le_sub_one_of_pos h1).trans (sub_le_iff_le_add'.mpr ?_)
  unfold Peel.weight
  split
  · have h : 0 ≤ 16*rate p := by unfold rate; positivity
    unfold price
    split
    · exact le_add_of_nonneg_right h
    split
    · exact min_le_left _ _
    · exact le_rfl
  next hn =>
    have hpr : R < p := hs.trans_lt (lt_of_not_ge hn)
    have hcut : cut ε p ≤ R/p := by
      rw [cut_eq, div_le_div_iff₀ (by positivity) hpp]
      nlinarith only [mul_le_mul_of_nonneg_right hR hpp.le]
    have hlt := hcut.trans_lt ((div_lt_one hpp).mpr hpr)
    let x := ε * log (p/R)
    have hx : 0 < x := mul_pos he (log_pos ((one_lt_div hr).mpr hpr))
    have hpow := (rpow_le_rpow (by unfold cut; positivity) hcut he.le).trans
      (Peel.deficit (by positivity) hx (by
        unfold x
        rw [log_div hpp.ne' hr.ne',log_div hr.ne' hpp.ne']
        exact le_of_eq (by ring)))
    change price M ε p ≤ 1 + 64 / (p:ℝ) * (1 + 1 / x)
    unfold price
    split
    · exact le_add_of_nonneg_right (by positivity)
    refine (min_le_right _ _).trans (add_le_add_right ?_ _)
    have e : (rate p)^2 = 1 / (p:ℝ) := by
      rw [rate,div_pow,one_pow,Real.sq_sqrt hpp.le]
    rw [e]
    rw [show 4*x/(1+x)/4=x/(1+x) by ring] at hpow
    have hlow : x/(1+x) ≤ 1 - cut ε p ^ ε := by linarith only [hpow]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hlow).trans_eq ?_
    field_simp
    ring

lemma log_best_budget (hM : 0 < M) (he : 0 < ε) (hu : ε ≤ 1)
    (hR : 4096 ≤ ε^2 * R) (hr : 0 < R) (hs : R ≤ S) :
    log (best M) ≤ Peel.budget M ε R S := by
  have h0 := best_ge hM
  refine (log_le_log (zero_lt_one.trans_le h0) (best_le hM he hu)).trans ?_
  rw [log_cost hM he,Peel.budget]
  refine add_le_add le_rfl ?_
  have hsub : primes M ε ⊆ Peel.primes M R := by
    intro p hp
    obtain ⟨hn,hp⟩ := mem_filter.mp hp
    have hh := (Nat.le_floor_iff (by positivity)).mp (Nat.le_of_lt_succ (mem_range.mp hn))
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor (hh.trans ?_),hp⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) M)]
  refine (sum_le_sum_of_subset_of_nonneg (f := fun p => log (price M ε p)) hsub
    (fun p hp _ => log_nonneg (price_ge he (Nat.mem_primesLE.mp hp).2))).trans ?_
  exact sum_le_sum fun p hp => log_price_le he hR hr hs (Nat.mem_primesLE.mp hp).2

#print axioms log_best_budget

end
end GN53.Full.Freq
