import SieveNumeric
namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 3000000
variable {B t j L F : ℕ} {R : Finset ℝ} {A : ℝ}

def penalty (t : ℕ) : ℝ := 1/(t:ℝ)^8
def radix (B : ℕ) := Real.sqrt (B+1)
def price (B F : ℕ) := 33292288*(B:ℝ)^5 / eps B F

lemma cap_bound (ht : 1 ≤ t) : (Cond.cap t:ℝ) ≤ 63*(t:ℝ)^12 := by
  unfold Cond.cap
  push_cast
  linarith [one_le_pow₀ (show (1:ℝ) ≤ t by exact_mod_cast ht) (n := 12)]

lemma tail_calc {m M w H a b u d v : ℝ} (hm : M ≤ m) (hp : 0 < M)
    (hw : 0 < w) (hb : 0 < b) (hu : 1 ≤ u) (ha : 0 ≤ a)
    (hh : H ≤ 63*u^12) (hd : 1/(16*b^2*u^4) ≤ d)
    (hv : 33292288*b^5*u^36*a ≤ v) (eq : w = v/(4*b*M)) :
    Freq.covBudget m M H w a ≤ 1/u^8 * (1/(4*u^4) * (d*m/2*w) / 2)^2 := by
  have up : 0 < u := by linarith
  have mp := hp.trans_le hm
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hx : m/M + 2*H ≤ 127*u^12*(m/M) := by
    have h1 := one_le_pow₀ hu (n := 12)
    have h2 := (one_le_div hp).mpr hm
    nlinarith only [hh,h1,h2,mul_le_mul_of_nonneg_left h2 (show 0 ≤ u^12 by positivity),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ m/M by positivity)]
  have hv' : 33292288*b^5*u^36*a ≤ w*(4*b*M) := hv.trans_eq ((eq_div_iff (by positivity)).mp eq).symm
  unfold Freq.covBudget
  calc
    _ ≤ 127*u^12*(m/M)*w*m*a := by gcongr
    _ ≤ 1/u^8 * (1/(4*u^4) * (1/(16*b^2*u^4)*m/2*w) / 2)^2 := by
      field_simp
      apply le_of_mul_le_mul_left _ hb
      linarith only [hv']
    _ ≤ _ := by gcongr

lemma radix_gt (hb : 1 ≤ B) : 1 < radix B := by
  unfold radix
  have h : (1:ℝ) ≤ B := by exact_mod_cast hb
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ B+1 by positivity),Real.sqrt_nonneg (B+1:ℝ)]

theorem tail (hb : 1 ≤ B) (ht : 1 ≤ t) (hm : (B+1)^t ≤ R.card)
    (ha : 0 ≤ A) (hl : price B F * (t:ℝ)^36 * A ≤ radix B ^ L)
    (hj : j < t) (hL : L ≤ j) :
    Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A ≤
      penalty t * (τ t * floorMass B F t R j / 2)^2 := by
  have hh := hl.trans (pow_le_pow_right₀ (radix_gt hb).le hL)
  have hv : 33292288*(B:ℝ)^5*(t:ℝ)^36*A ≤ eps B F * radix B ^ j := by
    unfold price at hh
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (eps_pos B F)] at hh
    exact hh.trans_eq (mul_comm _ _)
  apply tail_calc (by exact_mod_cast hm) (by positivity) (width_pos hb F t j)
    (by positivity) (by exact_mod_cast ht) ha (cap_bound ht) (density_bounds hb hj).1 hv
  simp only [width,radix,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

#print axioms tail_calc
#print axioms tail
end
end GN53.Full.Sieve
