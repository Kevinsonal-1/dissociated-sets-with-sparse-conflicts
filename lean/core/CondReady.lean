import CondHit
import CondCov
namespace GN53.Full.Cond
noncomputable section
open MeasureTheory Project Freq Finset
open scoped Classical

/-- Ready for the joint field of Project.of_integrals, using an estimate on
the original closed neighbourhood instead of the symmetrized load. -/
theorem ready {B t i j M D : ℕ} {Q R : Finset ℝ} {w : Marks B R}
    {η x F q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (ins : Instance Q N D) (sub : R ⊆ Q)
    (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t) (hi : i < t) (hx : x ∈ w.pool i)
    (he : 0 < η) (hs : η ≤ 1) (hp : 0 < μ j)
    (hM : 0 < M) (hF : 0 ≤ F) (H : Bound M F)
    (hc : ArcCov ν (arc B t η j) (width B t η j))
    (room : (cap t:ℝ) + (N x ∩ w.pool j).card * width B t η j +
      τ t * μ j / 2 ≤ farRate t * μ j)
    (var : covBudget R.card M (cap t) (width B t η j) F ≤ q * (τ t * μ j / 2)^2) :
    (∫ z, ind (x ∈ w.hits t η z i ∧ overload N (w.hits t η) μ t x j z) ∂box) ≤
      width B t η i * q := by
  have hn : neighbors N x (w.pool j) ⊆ N x ∩ w.pool j := by
    intro y hy
    obtain ⟨hy,_,h⟩ := mem_filter.mp hy
    exact mem_inter.mpr ⟨h.elim id (ins.sym x (sub (w.inside i hx)) y (sub (w.inside j hy))),hy⟩
  have hd : 0 ≤ width B t η j := by unfold width; positivity
  refine joint_box g hB ht hi hx he hs
    ⟨hp,hd,moment_of_cov hc H hF hd hM R.card (cap t),?_,var⟩
  have hle : ((neighbors N x (w.pool j)).card:ℝ) ≤ (N x ∩ w.pool j).card := by
    exact_mod_cast card_le_card hn
  linarith only [room,mul_le_mul_of_nonneg_right hle hd]

#print axioms ready
end
end GN53.Full.Cond
