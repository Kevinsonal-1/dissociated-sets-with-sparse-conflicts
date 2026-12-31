import SieveCut
namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 2800000
variable {B F t i j K : ℕ} {R : Finset ℝ}

def E (B F t : ℕ) (R : Finset ℝ) (i : ℕ) :=
  width B t (eps B F) i * (32256 * R.card)

def weight (B : ℕ) (i : ℕ) := ((i:ℝ)+1)^9 / radix B ^ i
def factor (B F : ℕ) := 132120576*(B:ℝ)^5 / eps B F

lemma sum_weight (hb : 1 ≤ B) : Summable (weight B) := by
  have hs := radix_gt hb
  have hp : 0 < radix B := by linarith
  have h : ‖(radix B)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hs
  have hu := summable_pow_mul_geometric_of_norm_lt_one 9 h
  have hv := (summable_nat_add_iff 1).mpr hu
  refine (hv.mul_right (radix B)).congr ?_
  intro n
  simp only [weight,Nat.cast_add,Nat.cast_one,pow_succ,inv_pow]
  field_simp

lemma weighted_term (hb : 1 ≤ B) (hk : 1 ≤ K) (hm : K*(B+1)^t ≤ R.card) (i : ℕ) :
    ((i:ℝ)+1) * (E B F t R i / (floorMass B F t R i)^2) ≤
      factor B F / K * weight B i := by
  have hp := eps_pos B F
  have hw := width_pos hb F t i
  have hK : (0:ℝ) < K := by exact_mod_cast hk
  have hr : 0 < radix B := zero_lt_one.trans (radix_gt hb)
  have hR : (K:ℝ)*((B:ℝ)+1)^t ≤ R.card := by exact_mod_cast hm
  have hm' : (0:ℝ) < R.card := lt_of_lt_of_le (by positivity) hR
  have h₁ := (density_bounds hb (Nat.lt_succ_self i)).1
  rw [Nat.cast_succ] at h₁
  have h₂ : 0 < density B i := by unfold density radius; positivity
  unfold E floorMass predicted
  calc
    _ ≤ ((i:ℝ)+1) * ((width B t (eps B F) i * (32256 * R.card)) /
      (1/(16*(B:ℝ)^2*((i:ℝ)+1)^4) * R.card / 2 * width B t (eps B F) i)^2) := by
        gcongr
    _ = factor B F * weight B i * (((B:ℝ)+1)^t / R.card) := by
      unfold factor weight
      rw [show width B t (eps B F) i = eps B F * radix B ^ i /
        (4*B*((B:ℝ)+1)^t) from rfl]
      field_simp
      ring
    _ ≤ factor B F * weight B i * (1 / K) := by
      have h : 0 ≤ factor B F * weight B i := by unfold factor weight; positivity
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hm' hK).mpr (by linarith)) h
    _ = _ := by ring

theorem weighted_sum (hb : 1 ≤ B) (F : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, ∀ R : Finset ℝ, K*(B+1)^t ≤ R.card →
      (∑ i ∈ range t, ((i:ℝ)+1) * (E B F t R i / (floorMass B F t R i)^2)) ≤ 1/64 := by
  obtain ⟨K,hk⟩ := exists_nat_gt (max (0:ℝ) (64 * factor B F * ∑' i, weight B i))
  have hK := lt_of_le_of_lt (le_max_left _ _) hk
  have hK' : 1 ≤ K := by exact_mod_cast hK
  refine ⟨K,hK',?_⟩
  intro t R hm
  refine (sum_le_sum (fun i _ => weighted_term hb hK' hm i)).trans ?_
  rw [← mul_sum]
  have hp := eps_pos B F
  have hr : 0 < radix B := zero_lt_one.trans (radix_gt hb)
  have h := (sum_weight hb).sum_le_tsum (range t) (fun i _ => by unfold weight; positivity)
  refine (mul_le_mul_of_nonneg_left h (by unfold factor; positivity : 0 ≤ factor B F / K)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hK]
  linarith only [lt_of_le_of_lt (le_max_right _ _) hk]

#print axioms weighted_sum
end
end GN53.Full.Sieve
