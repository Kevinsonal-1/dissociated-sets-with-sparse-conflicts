import FreqFactor
namespace GN53.Full.Freq
noncomputable section
open Finset

def cut (ε : ℝ) (p : ℕ) : ℝ := (64*rate p / ε)^2

def price (M : ℕ) (ε : ℝ) (p : ℕ) : ℝ :=
  if cut ε p < 1/(M:ℝ) then 1
  else if cut ε p < 1 then
    min (1 + 16*rate p) (1 + 64*(rate p)^2/(1-(cut ε p)^ε))
  else 1 + 16*rate p

def primes (M : ℕ) (ε : ℝ) :=
  (range (⌊4096*(M:ℝ)/ε^2⌋₊ + 1)).filter Nat.Prime

def cost (M : ℕ) (ε : ℝ) : ℝ :=
  (M:ℝ)^ε * ∏ p ∈ primes M ε, price M ε p

variable {M p : ℕ} {ε : ℝ}

lemma half_pow (he : 0 < ε) (hu : ε ≤ 1) : (1/2:ℝ)^ε ≤ 1 - ε/4 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/2),Real.log_div one_ne_zero (by norm_num),
    Real.log_one,zero_sub,neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have hh : ε / 2 + 1 ≤ Real.exp (Real.log 2 * ε) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 1-ε/4 by linarith)]

lemma cut_eq (ε : ℝ) (p : ℕ) : cut ε p = 4096 / ((p:ℝ)*ε^2) := by
  unfold cut rate
  rw [div_pow,mul_pow,div_pow,Real.sq_sqrt (by positivity)]
  ring

lemma adequate (he : 0 < ε) (hp : p.Prime) :
    Sufficient M ε p (price M ε p) := by
  have hr := (rate_bounds hp).1
  have hb : 0 < cut ε p := by unfold cut; positivity
  have hsc : 64*rate p ≤ ε*Real.sqrt (cut ε p) := by
    unfold cut
    rw [Real.sqrt_sq (by positivity),mul_div_cancel₀ _ he.ne']
  unfold price
  split
  · rename_i h
    exact Or.inr ⟨_,hb,hsc,le_rfl,Or.inl h⟩
  split
  · rename_i h
    by_cases hle : 1 + 16*rate p ≤ 1 + 64*(rate p)^2/(1-(cut ε p)^ε)
    · exact Or.inl (le_min le_rfl hle)
    rw [min_eq_right (le_of_not_ge hle)]
    have hh := sub_pos.mpr (Real.rpow_lt_one hb.le h he)
    refine Or.inr ⟨_,hb,hsc,le_add_of_nonneg_right (by positivity),
      Or.inr ⟨4*(1-(cut ε p)^ε), by positivity, by linarith, ?_⟩⟩
    exact le_of_eq (by field_simp; ring)
  · exact Or.inl le_rfl

lemma price_one (he : 0 < ε) (hp : p.Prime) (hM : 0 < M)
    (hn : p ∉ primes M ε) : price M ε p = 1 := by
  have hv : 4096*(M:ℝ)/ε^2 < p := by
    apply (Nat.floor_lt (by positivity)).mp
    by_contra! h
    exact hn (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),hp⟩)
  have h := hp.pos
  have hcut : cut ε p < 1/(M:ℝ) := by
    rw [cut_eq,div_lt_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (div_lt_iff₀ (by positivity)).mp hv
  exact ite_eq_left hcut

lemma price_ge (he : 0 < ε) (hp : p.Prime) : 1 ≤ price M ε p := by
  rcases adequate (M := M) he hp with h|⟨_,_,_,h,_⟩
  · exact le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (rate_bounds hp).1.le)) h
  · exact h

theorem elementary (hM : 0 < M) (he : 0 < ε) (hu : ε ≤ 1) :
    Bound M (cost M ε) := by
  exact bound_of_factors (T := primes M ε) (L := price M ε) he
    (fun _ h => (mem_filter.mp h).2) (fun _ hp => zero_le_one.trans (price_ge he hp))
    (fun _ hp hn => price_one he hp hM hn)
    (fun _ hp => factor hp hM he (half_pow he hu) (adequate he hp))

lemma cost_ge (hM : 0 < M) (he : 0 < ε) : 1 ≤ cost M ε := by
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (by exact_mod_cast hM) he.le
  · have aux (S : Finset ℕ) (hs : S ⊆ primes M ε) : 1 ≤ ∏ p ∈ S, price M ε p := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert p s hp ih =>
        rw [prod_insert hp]
        exact one_le_mul_of_one_le_of_one_le (price_ge he (mem_filter.mp (hs (mem_insert_self ..))).2)
          (ih (fun _ h => hs (mem_insert_of_mem h)))
    exact aux _ (Subset.refl _)

#print axioms elementary
#print axioms cost_ge
end
end GN53.Full.Freq
