import Criterion
import Rotate

namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset
set_option maxHeartbeats 2400000

theorem pair {J : ℝ → Prop} {δ : ℝ} (h : Test (fun r => ind (J r)))
    (hm : (∫ r, ind (J r) ∂unit) = δ)
    (hg : ∀ q : ℕ, 0 < q → ∀ r : ℝ, (∑ k ∈ range q, ind (J (r+(k:ℝ)/q))) ≤ q*δ+1) :
    Freq.Pair unit J δ := by
  intro n m hn hn' c d
  let f (r : ℝ) := ind (J r)
  let A := wave f n c
  let T := wave f m d
  have ha : Test A := h.wave_ok n c
  have ht : Test T := h.wave_ok m d
  have a : (∫ r, A r ∂unit) = δ := (average h hn c).trans hm
  have b : (∫ r, T r ∂unit) = δ := (average h hn' d).trans hm
  have ub : (∫ r, A r*T r ∂unit) ≤ δ*δ + δ * Freq.kernel n.natAbs m.natAbs := by
    rcases le_total m.natAbs n.natAbs with l|l
    · exact orbit_product h (fun _ => ind_nn _) hm hg hn l c d
    have he : Freq.kernel n.natAbs m.natAbs = Freq.kernel m.natAbs n.natAbs := by
      unfold Freq.kernel
      rw [Nat.gcd_comm,max_comm]
    rw [he]
    simp_rw [mul_comm (A _) (T _)]
    exact orbit_product h (fun _ => ind_nn _) hm hg hn' l d c
  have e : (fun r => Freq.term J δ n c r * Freq.term J δ m d r) =
      (fun r => A r*T r - A r*δ - δ*T r + δ*δ) := by
    funext r
    unfold A T wave f Freq.term
    ring
  have h1 := (ha.prod ht).int
  have h2 := ha.int.mul_const δ
  have h3 := ht.int.const_mul δ
  have h4 := integrable_const (μ:=unit) (δ*δ)
  rw [e]
  refine ⟨((h1.sub h2).sub h3).add h4,?_⟩
  have h12 : Integrable (fun r => A r*T r - A r*δ) unit := h1.sub h2
  have h123 : Integrable (fun r => A r*T r - A r*δ - δ*T r) unit := h12.sub h3
  rw [integral_add h123 h4,integral_sub h12 h3,
    integral_sub h1 h2, integral_mul_const, integral_const_mul,a,b,integral_const]
  simp only [probReal_univ,one_smul]
  linarith

theorem arcs {B : ℕ} (hb : 1 ≤ B) : ArcEstimate B := by
  intro F t i hi
  let η := eps B F
  let a := B * (∑ k ∈ range i, target B t η k)
  let b := target B t η i
  have hp := eps_pos B F
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hB0 : (0:ℝ) < B := by linarith
  have hd (k : ℕ) : 0 ≤ width B t η k := by unfold width η; positivity
  have hn (k : ℕ) : 0 ≤ acc B t η k := by
    induction k with
    | zero => simp [acc]
    | succ k ih => rw [acc]; exact add_nonneg (by positivity) (hd k)
  have ht (k : ℕ) : 0 ≤ target B t η k := add_nonneg (mul_nonneg hB0.le (hn k)) (hd k)
  have ha : 0 ≤ a := mul_nonneg hB0.le (sum_nonneg fun k _ => ht k)
  have he : b-a = width B t η i := by unfold a b; rw [target_step];ring
  have hl : a ≤ b := sub_nonneg.mp (he.symm ▸ hd i)
  have hu : b < 1 := by
    have hs := single_le_sum (f := target B t η) (fun k _ => ht k) (mem_range.mpr hi)
    have hs' : B * (∑ k ∈ range t, target B t η k) < η := target_total hb t hp
    have he' : η ≤ 1 := eps_small _ _
    unfold b
    nlinarith [ht i]
  apply pair (valid B t η i)
  · have hc := Cond.arc_mass ha hl hu 0
    simp only [add_zero,he] at hc
    exact hc
  intro q hq r
  exact (grid hq r a b hl).trans_eq (by rw [he])

theorem via_rounding {B : ℕ} (hb : 1 ≤ B) (C : ℕ) (h : Rounding B) :
    Reduction B C := reduction_of_plan hb C (arcs hb) h

#print axioms arcs
#print axioms via_rounding
end
end GN53.Full.Torus
