import Ledger
namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 2400000
variable {B t j L F : ℕ} {R : Finset ℝ} {A q e : ℝ}

lemma density_bounds (hb : 1 ≤ B) (hj : j < t) :
    1/(16 * (B:ℝ)^2 * (t:ℝ)^4) ≤ density B j ∧ density B j ≤ 1 := by
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hj' : (j:ℝ)+1 ≤ t := by exact_mod_cast hj
  have ht : (1:ℝ) ≤ t := by linarith
  have hd : 4 ≤ 4*(B:ℝ)*(j+1:ℝ)*(j+2:ℝ) := by
    calc
      _ ≤ 4*(B:ℝ)*1*1 := by linarith
      _ ≤ _ := by gcongr <;> linarith
  have hu : 4*(B:ℝ)*(j+1:ℝ)*(j+2:ℝ) ≤ 8*B*(t:ℝ)^2 := by
    calc
      _ ≤ 4*(B:ℝ)*t*(2*t) := by gcongr; linarith
      _ = _ := by ring
  have hr : 1/(8*B*(t:ℝ)^2) ≤ radius B j :=
    one_div_le_one_div_of_le (by linarith) hu
  have hl : radius B j ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hd
  unfold density
  constructor
  · calc
      _ = 4*(1/(8*B*(t:ℝ)^2))^2 := by field_simp; ring
      _ ≤ _ := by gcongr
  · have hn : 0 ≤ radius B j := by unfold radius; positivity
    nlinarith

theorem err_bound (hb : 1 ≤ B) (ht : 64*B ≤ t) (hj : j < t)
    (he : e ≤ R.card/(t:ℝ)^10) :
    2*e + 2*(R.card/(t:ℝ)^10) ≤ τ t * predicted B R j / 8 := by
  have ht' : (64:ℝ)*B ≤ t := by exact_mod_cast ht
  have hp : 0 < t := by omega
  have hh := (density_bounds hb hj).1
  unfold predicted τ
  calc
    _ ≤ 4*(R.card/(t:ℝ)^10) := by linarith
    _ ≤ 1/(4*(t:ℝ)^4) * (1/(16*(B:ℝ)^2*(t:ℝ)^4) * R.card) / 8 := by
      have hsq : 2048*(B:ℝ)^2 ≤ (t:ℝ)^2 := by
        nlinarith [pow_le_pow_left₀ (by positivity) ht' 2]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) R.card)]
    _ ≤ _ := by gcongr

lemma zero_of_tail {m M H w X u : ℝ} (hm : 0 < m) (hw : 0 < w)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (ha : 1 ≤ A) (hq : q ≤ 1)
    (hx : 0 ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1) (hxm : X ≤ m)
    (tail : Freq.covBudget m M H w A ≤ q * (u * (X / 2 * w) / 2)^2) :
    H ≤ u * X / 8 * w := by
  have lo : 2*H*w*m ≤ Freq.covBudget m M H w A := by
    unfold Freq.covBudget
    calc
      _ ≤ (m/M + 2*H)*w*m := by gcongr; exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ha
  have hux : u*X ≤ m := (mul_le_of_le_one_left hx hu').trans hxm
  have hq' := mul_le_mul_of_nonneg_right hq (sq_nonneg (u * (X / 2 * w) / 2))
  apply le_of_mul_le_mul_right _ (show 0 < w*m by positivity)
  nlinarith only [lo,tail,hq',
    mul_le_mul_of_nonneg_right hux (show 0 ≤ u*X*w^2 by positivity),
    show 0 ≤ u*X*w^2*m by positivity]

theorem numeric_of_tail (hb : 1 ≤ B) (ht : 64*B ≤ t) (hm : 0 < R.card)
    (he : e ≤ R.card/(t:ℝ)^10) (ha : 1 ≤ A) (hq : q ≤ 1)
    (tail : ∀ j < t, L ≤ j →
      Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A ≤
        q * (τ t * floorMass B F t R j / 2)^2) :
    Numeric B F t L R e (R.card/(t:ℝ)^10) := by
  refine ⟨fun _ hj => err_bound hb ht hj he,?_⟩
  intro i hi hl
  have hs := slack (show 4 ≤ t by omega)
  exact zero_of_tail (by exact_mod_cast hm) (width_pos hb F t i)
    (by positivity) (by positivity) ha hq (by unfold predicted density; positivity)
    hs.1.le (by linarith [hs.2.1]) (mul_le_of_le_one_left (by positivity)
      (density_bounds hb hi).2) (tail i hi hl)

lemma prob_budget (ht : 16 ≤ t) (hm : 0 < R.card) {c : ℝ}
    (hc : c ≤ 1/(t:ℝ)^12) :
    c + R.card*c/(R.card/(t:ℝ)^10) +
      R.card*(64/((t^12:ℕ):ℝ))/(R.card/(t:ℝ)^10) < 3/4 := by
  have hp : (16:ℝ) ≤ t := by exact_mod_cast ht
  have tp : 0 < (t:ℝ) := by linarith
  have mp : (0:ℝ) < R.card := by exact_mod_cast hm
  push_cast
  have h2 : (t:ℝ)^2 ≤ (t:ℝ)^12 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ 1/(t:ℝ)^2 + R.card*(1/(t:ℝ)^12)/(R.card/(t:ℝ)^10) +
        R.card*(64/(t:ℝ)^12)/(R.card/(t:ℝ)^10) := by
      have h := hc.trans (one_div_le_one_div_of_le (by positivity) h2)
      gcongr
    _ = 66/(t:ℝ)^2 := by field_simp; ring
    _ < _ := by field_simp; nlinarith

lemma err_choice (ht : 1 ≤ t) (R : Finset ℝ) :
    R.card/(t:ℝ)^15 ≤ R.card/(t:ℝ)^10 := by
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast ht) (by decide))

#print axioms prob_budget
#print axioms err_choice
#print axioms density_bounds
#print axioms err_bound
#print axioms numeric_of_tail
end
end GN53.Full.Sieve
