import FreqFactor

namespace GN53.Full.Peel
open Finset Freq Real
noncomputable section

variable {M p : ℕ} {ε R S : ℝ}

lemma deficit {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : x ≤ -log b * ε) : b ^ ε ≤ 1 - (4*x/(1+x))/4 := by
  rw [Real.rpow_def_of_pos hb, show 1 - (4*x/(1+x))/4 = (1+x)⁻¹ by field_simp; ring]
  rw [← neg_neg (log b * ε), Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  linarith [Real.add_one_le_exp (-(log b * ε))]

lemma half (he : 0 < ε) (hu : ε ≤ 1) : (1/2:ℝ)^ε ≤ 1-ε/4 := by
  have h : (1/2:ℝ) ≤ -log (1/2) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine (deficit (ε := ε) (b := 1/2) (by norm_num) (by positivity : 0 < 1/2*ε)
    (mul_le_mul_of_nonneg_right h he.le)).trans ?_
  field_simp
  nlinarith

def weight (ε R S : ℝ) (p : ℕ) : ℝ :=
  if (p:ℝ) ≤ S then 16 * rate p
  else 64 / (p:ℝ) * (1 + 1 / (ε * log (p/R)))

def primes (M : ℕ) (R : ℝ) : Finset ℕ := Nat.primesLE ⌊R*M⌋₊

lemma scale (he : 0 < ε) (hR : 4096 ≤ ε^2 * R) (hr : 0 < R) :
    64 * rate p ≤ ε * √(R / p) := by
  have h : 64 ≤ ε * √R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr.le]
    norm_num
    exact hR
  rw [Real.sqrt_div hr.le, ← mul_div_assoc, rate, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma large (he : 0 < ε) (hR : 4096 ≤ ε^2 * R) (hr : 0 < R) (hS : R ≤ S) : Sufficient M ε p (1 + weight ε R S p) := by
  unfold weight
  split
  · exact Or.inl le_rfl
  next h =>
    have hpr : R < p := hS.trans_lt (lt_of_not_ge h)
    have hpp : (0:ℝ) < p := hr.trans hpr
    let x := ε * log (p/R)
    have hx : 0 < x := mul_pos he (log_pos ((one_lt_div hr).mpr hpr))
    refine Or.inr ⟨R/p, by positivity, scale he hR hr, ?_, Or.inr
      ⟨4*x/(1+x), by positivity, deficit (by positivity) hx ?_, ?_⟩⟩
    · change 1 ≤ 1 + 64 / (p:ℝ) * (1 + 1 / x)
      exact le_add_of_nonneg_right (by positivity)
    · unfold x
      rw [log_div hpp.ne' hr.ne', log_div hr.ne' hpp.ne']
      exact le_of_eq (by ring)
    · have e : (rate p)^2 = 1 / (p:ℝ) := by
        rw [rate,div_pow,one_pow,Real.sq_sqrt hpp.le]
      rw [e]
      change 1 + 256 * (1 / (p:ℝ)) / (4*x/(1+x)) ≤ 1 + 64 / (p:ℝ) * (1 + 1/x)
      exact le_of_eq (by field_simp; ring)

#print axioms large
end
end GN53.Full.Peel
