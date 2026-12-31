import SieveBudget
import Combine
namespace GN53.Full.Sieve
noncomputable section
open Finset Filter Ledger
set_option maxHeartbeats 3000000
variable {B : ℕ}

def Concentration (B : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ R : Finset ℝ, spaced R → (∀ x ∈ R, 8 ≤ x) →
    (B+1)^t ≤ R.card → ∀ U ⊆ R,
    prob (fun z => ¬ regular B t (R.card/(t:ℝ)^10) (draw z) U) ≤ 1/(t:ℝ)^12

theorem scalar (hb : 1 ≤ B) (hc : Concentration B) : ScalarSieve B := by
  intro F
  obtain ⟨K,hK,hweighted⟩ := weighted_sum hb F
  refine ⟨K,coeff B,hK,coeff_pos hb,?_⟩
  unfold Concentration at hc
  filter_upwards [hc,exp_room hb F,eventually_ge_atTop (64*B)] with t hs hl ht
  intro R hsp hY hm
  have ht' : 64 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  have hm' : (B+1)^t ≤ R.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hr : 10 ≤ R.card := by
    refine le_trans ?_ hm'
    calc
      10 ≤ 2^4 := by norm_num
      _ ≤ (B+1)^t := (Nat.pow_le_pow_left (by omega : 2 ≤ B+1) 4).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hp : 0 < R.card := by omega
  have hq : penalty t ≤ 1 := by
    unfold penalty
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by exact_mod_cast ht1)
  have hq' : 0 ≤ penalty t := by unfold penalty; positivity
  have ha : 1 ≤ Real.exp (coeff B * Real.sqrt t) := by
    have := coeff_pos hb
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hv := fun j (hj : j < t) (hL : splitAt t ≤ j) =>
    tail hb ht1 hm' (zero_le_one.trans ha) hl hj hL
  have hn := numeric_of_tail hb ht hp le_rfl ha hq hv
  obtain ⟨cut,ls⟩ := split_size t
  have small := cost hb ht' hm' hr ha cut ls hv (hweighted t R hm)
  refine ⟨splitAt t,R.card/(t:ℝ)^10,R.card/(t:ℝ)^10,penalty t,1/(t:ℝ)^12,
    ⟨hn,cut,hq',hr,hv,small⟩,by positivity,hs R hsp hY hm',?_⟩
  exact prob_budget (by omega) hp le_rfl

theorem reduction (hb : 1 ≤ B) (hc : Concentration B) (C : ℕ) : Reduction B C :=
  Ledger.main hb C (scalar hb hc)

#print axioms scalar
#print axioms reduction
end
end GN53.Full.Sieve
