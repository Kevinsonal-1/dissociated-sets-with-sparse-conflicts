import FreqLimit
import FreqJoin
namespace GN53.Full.Freq
noncomputable section
open Finset
/- Retain the sqrt denominator throughout the finite prime recursion.
The proof reuses the same steps as bound_of_factors, elementary, best_bound. -/
open Real Filter Asymptotics
theorem sharp_of_factors {M : ℕ} {ε : ℝ} {L : ℕ → ℝ} {T : Finset ℕ}
    (he : 0 < ε) (ht : ∀ p ∈ T, Nat.Prime p)
    (hL : ∀ p : ℕ, p.Prime → 0 ≤ L p) (hT : ∀ p : ℕ, p.Prime → p ∉ T → L p = 1)
    (hf : ∀ p : ℕ, p.Prime → Factor M ε p (L p)) :
    Sharp M ((M:ℝ)^ε * ∏ p ∈ T, L p) := by
  intro s hs hm
  let P := T ∪ s.biUnion Nat.primeFactors
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact ht p h
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp h
    exact (Nat.mem_primeFactors.mp ha).1
  have hsub : T ⊆ P := subset_union_left
  have eq : ∏ p ∈ T, L p = ∏ p ∈ P, L p :=
    prod_subset hsub (fun p h h' => hT p (hp p h) h')
  have hc (a) (ha : a ∈ s) (p) (h : val p a ≠ 0) : p ∈ P := by
    apply mem_union_right
    exact mem_biUnion.mpr ⟨a,ha,by simpa [← Nat.support_factorization, Finsupp.mem_support_iff,val] using h⟩
  refine (iterate he hs hm hp (fun p h => hL p (hp p h)) (fun p h => hf p (hp p h)) hc).trans ?_
  rw [Real.rpow_add_of_nonneg (by positivity) (by norm_num) he.le,Real.rpow_one,eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) he.le) (by positivity))
      (prod_nonneg fun p h => hL p (hp p h))

variable {M : ℕ} {ε : ℝ}
theorem sharp_elementary (hM : 0 < M) (he : 0 < ε) (hu : ε ≤ 1) :
    Sharp M (cost M ε) := by
  exact sharp_of_factors (T := primes M ε) (L := price M ε) he
    (fun _ h => (mem_filter.mp h).2) (fun _ hp => zero_le_one.trans (price_ge he hp))
    (fun _ hp hn => price_one he hp hM hn)
    (fun _ hp => factor hp hM he (half_pow he hu) (adequate he hp))

theorem best_sharp (hM : 0 < M) : Sharp M (best M) := by
  intro s hs hm
  by_cases h : s.Nonempty
  · have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr h
    rw [mul_comm,← div_le_iff₀ hp]
    apply le_csInf (has_cost M)
    rintro _ ⟨ε,hε,rfl⟩
    rw [div_le_iff₀ hp,mul_comm (cost M ε)]
    exact sharp_elementary hM hε.1 hε.2 s hs hm
  · simp [not_nonempty_iff_eq_empty.mp h]


/-- The GCD sum estimate with an arbitrarily small coefficient in the exponent. -/
theorem gcd_sum_subexp {η : ℝ} (hη : 0 < η) :
    ∀ᶠ M : ℕ in atTop, Sharp M (exp (η * √(log M))) := by
  filter_upwards [eventually_gt_atTop 0,log_best_abel.bound hη] with M hM h
  have h1 := best_ge hM
  rw [Real.norm_of_nonneg (log_nonneg h1),Real.norm_of_nonneg (sqrt_nonneg _)] at h
  intro s hs hm
  exact (best_sharp hM s hs hm).trans (mul_le_mul_of_nonneg_left
    ((log_le_iff_le_exp (zero_lt_one.trans_le h1)).mp h) (by positivity))

theorem best_target {B t j : ℕ} {η : ℝ} (hM : 0 < M)
    (ha : 0 ≤ B * (∑ k ∈ range j, target B t η k))
    (hd : 0 ≤ width B t η j) (hb : target B t η j < 1) (N h : ℕ) :
    Cond.Moment Cond.unit (Cond.arc B t η j) (width B t η j)
      (covBudget N M h (width B t η j) (best M)) N h := by
  have e : target B t η j - B * (∑ k ∈ range j, target B t η k) = width B t η j := by
    rw [target_step B t η j,add_sub_cancel_left]
  have hv := sub_nonneg.mp (e.symm ▸ hd : 0 ≤
    target B t η j - B * (∑ k ∈ range j, target B t η k))
  have hm := best_moment hM ha hv hb N h
  rw [e] at hm
  exact hm

theorem frequency_branch {b : ℕ} (hb : 1 < b) :
    (∀ t : ℕ, 1 ≤ best (b^t) ∧ Sharp (b^t) (best (b^t)) ∧ Bound (b^t) (best (b^t))) ∧
    ((fun t : ℕ => log (best (b^t))) =o[atTop] (fun t : ℕ => √(t:ℝ))) ∧
    (∀ (t N h : ℕ) (u v : ℝ), 0 ≤ u → u ≤ v → v < 1 →
      Cond.Moment Torus.unit (arcI u v) (v-u)
        (covBudget N (↑(b^t : ℕ)) h (v-u) (best (b^t))) N h) := by
  have hp (t : ℕ) := pow_pos (by omega : 0 < b) t
  exact ⟨fun t => ⟨best_ge (hp t), best_sharp (hp t), best_bound (hp t)⟩, log_best_pow hb,
    fun t N h _ _ hu huv hv => best_moment (hp t) hu huv hv N h⟩

#print axioms best_sharp
#print axioms gcd_sum_subexp
#print axioms best_target
#print axioms frequency_branch

end
end GN53.Full.Freq
