import Cycle
namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset
set_option maxHeartbeats 2500000
variable {f : ℝ → ℝ} {δ : ℝ} {n m : ℤ}

theorem orbit_product (h : Test f) (hnn : ∀ z, 0 ≤ f z)
    (hmass : (∫ l, f l ∂unit) = δ)
    (hgrid : ∀ q : ℕ, 0 < q → ∀ r : ℝ, (∑ k ∈ range q, f (r+(k:ℝ)/q)) ≤ q*δ+1)
    (hn : n ≠ 0) (hle : m.natAbs ≤ n.natAbs) (c d : ℝ) :
    (∫ l, wave f n c l * wave f m d l ∂unit) ≤ δ*δ + δ * Freq.kernel n.natAbs m.natAbs := by
  obtain ⟨q,hq,hker,hshift⟩ := orbit hn hle
  let Y (k : ℕ) (l : ℝ) := wave f n c l * f (d+l*m+(k:ℝ)/q)
  have eq (k : ℕ) :
      (∫ l, Y k l ∂unit) = ∫ l, wave f n c l * wave f m d l ∂unit := by
    obtain ⟨u,i,j,hi,hj⟩ := hshift k
    have step (l : ℝ) : Y k l = wave f n c (l+u) * wave f m d (l+u) := by
      unfold Y wave
      rw [add_mul,add_mul,hi,hj,← add_assoc,← add_assoc,← add_assoc,h.period,h.period]
    simp only [step]
    exact translate _ ((h.wave_ok n c).prod (h.wave_ok m d)).per u
  have yi (k : ℕ) : Integrable (Y k) unit := by
    have e : Y k = fun l => wave f n c l * wave f m (d+(k:ℝ)/q) l := by
      funext l
      unfold Y wave
      rw [add_right_comm d]
    rw [e]
    exact ((h.wave_ok n c).prod (h.wave_ok _ _)).int
  have bound (l : ℝ) :
      (∑ k ∈ range q, Y k l) ≤ wave f n c l * (q*δ+1) := by
    unfold Y
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hgrid q hq _) (hnn _)
  have hb := integral_mono (integrable_finsetSum _ (fun k _ => yi k))
    ((h.wave_ok n c).int.mul_const (q*δ+1)) bound
  rw [integral_finsetSum _ (fun k _ => yi k),integral_mul_const,average h hn c,hmass] at hb
  simp only [eq,sum_const,card_range,nsmul_eq_mul] at hb
  rw [hker]
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ hp).mp
  refine hb.trans_eq ?_
  field_simp
#print axioms orbit_product
end
end GN53.Full.Torus
