import Plane
import SieveCut
import Combine
namespace GN53.Full.Clamp
noncomputable section
open Finset Sieve Filter
set_option maxHeartbeats 4000000
variable {R : Finset ℝ} {B t M : ℕ} {A : ℝ}

lemma support (hb : 1 ≤ B) (ht : 64*B ≤ t) {i : ℕ} (hi : i < t) :
    1/((t^11:ℕ):ℝ) ≤ radius B i ∧ radius B i + 1/((t^11:ℕ):ℝ) < 1/2 := by
  have hp : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hh : (64:ℝ)*B ≤ t := by exact_mod_cast ht
  have hh' : (i:ℝ)+1 ≤ t := by exact_mod_cast hi
  have ht' : (1:ℝ) ≤ t := by linarith
  have h1 : 8 ≤ 4*(B:ℝ)*(i+1:ℝ)*(i+2:ℝ) := by
    calc
      _ = 4*(1:ℝ)*1*2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have h2 : 4*(B:ℝ)*(i+1:ℝ)*(i+2:ℝ) ≤ (t:ℝ)^11 := by
    calc
      _ ≤ ((t:ℝ)/2)*t*(2*t) := by gcongr <;> linarith
      _ = (t:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht' (by decide)
  unfold radius
  push_cast
  have h3 := one_div_le_one_div_of_le (by linarith) h1
  have h4 := one_div_le_one_div_of_le (by linarith) h2
  exact ⟨h4,by linarith⟩

lemma variance {m : ℕ} (ht : 0 < t) (hm : M ≤ m) (hp : 0 < M) (ha : 0 ≤ A)
    (h : 2176*(t:ℝ)^44*A ≤ M) :
    Freq.covBudget m M 8 1 A ≤ (1/(8*(t:ℝ)^24)) * (m/(4*(t:ℝ)^10))^2 := by
  have h' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hp' : 0 < (M:ℝ) := by exact_mod_cast hp
  unfold Freq.covBudget
  have e : (m:ℝ)/M + 2*8 ≤ 17*m/M := by field_simp;linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e zero_le_one) (by positivity)) ha).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ))]

theorem regular_bound (hb : 1 ≤ B) (ht : 64*B ≤ t) (hs : spaced R) (hY : ∀ x ∈ R, 8 ≤ x)
    (hm : M ≤ R.card) (hp : 0 < M) (ha : 0 ≤ A) (bound : Freq.Bound M A)
    (h : 2176*(t:ℝ)^44*A ≤ M) (U : Finset ℝ) (sub : U ⊆ R) :
    prob (fun z => ¬ regular B t (R.card/(t:ℝ)^10) (draw z) U) ≤ 1/(t:ℝ)^12 := by
  have ht' : (8:ℝ) ≤ t := by exact_mod_cast (show 8 ≤ t by omega)
  have htp : 0 < t := by omega
  have him := hp.trans_le hm
  refine (concentration hp ha bound (pow_pos htp 11)
    (fun i hi => (support hb ht hi).1) (fun i hi => (support hb ht hi).2)
    hs hY (by positivity) (variance htp hm hp ha h) ?_ U sub).trans ?_
  · push_cast
    field_simp
    nlinarith [show (1:ℝ) ≤ t^11 by exact one_le_pow₀ (by linarith)]
  · push_cast
    field_simp
    nlinarith [show (1:ℝ) ≤ t^11 by exact one_le_pow₀ (by linarith)]

lemma reserves (hb : 1 ≤ B) (F : ℕ) :
    ∀ᶠ t : ℕ in atTop, 2176*(t:ℝ)^44*Real.exp (coeff B * Real.sqrt t) ≤
      (((B+1)^t:ℕ):ℝ) := by
  have hr := radix_gt hb
  have hn : ‖(radix B)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hr
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 44 hn).tendsto_atTop_zero
  have he := hs.eventually (gt_mem_nhds (show (0:ℝ) < 1/2176 by norm_num))
  filter_upwards [he,exp_room hb F,eventually_ge_atTop 1] with t h h' ht
  have h1 : 2176*(t:ℝ)^44 ≤ radix B ^ t := by
    change (t:ℝ)^44 * ((radix B)⁻¹)^t < 1/2176 at h
    rw [inv_pow,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by norm_num)] at h
    linarith
  have hh : 1 ≤ price B F := by
    unfold price
    rw [le_div_iff₀ (eps_pos B F)]
    linarith [eps_small B F,one_le_pow₀ (show (1:ℝ) ≤ B by exact_mod_cast hb) (n:=5)]
  have h2 := h'.trans (pow_le_pow_right₀ hr.le (split_size t).1)
  have h3 := (le_mul_of_one_le_left (Real.exp_pos _).le
      (one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ (show (1:ℝ) ≤ t by exact_mod_cast ht) (n:=36)))).trans h2
  refine (mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [← mul_pow,← sq]
  unfold radix
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  rfl

#print axioms reserves
#print axioms regular_bound
end
end GN53.Full.Clamp
