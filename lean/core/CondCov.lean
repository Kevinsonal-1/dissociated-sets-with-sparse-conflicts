import Cond
import Freq
namespace GN53.Full.Cond
open Finset MeasureTheory Project Freq
noncomputable section
open scoped Classical

def residual (J : ℝ → Prop) (δ c : ℝ) (n : ℤ) (l : ℝ) :=
  ind (J (c + l*n)) - δ

def ArcCov (ν : Measure ℝ) (J : ℝ → Prop) (δ : ℝ) :=
  ∀ (a b : ℤ), a ≠ 0 → b ≠ 0 → ∀ c d : ℝ,
    Integrable (fun l => residual J δ c a l * residual J δ d b l) ν ∧
    (∫ l, residual J δ c a l * residual J δ d b l ∂ν) ≤ δ * kernel a.natAbs b.natAbs

theorem moment_of_cov {M : ℕ} {ν : Measure ℝ} {J : ℝ → Prop} {δ D : ℝ}
    (hcov : ArcCov ν J δ) (H : Bound M D) (hD : 0 ≤ D) (hd : 0 ≤ δ)
    (hM : 0 < M) (m h : ℕ) : Moment ν J δ (covBudget m M h δ D) m h := by
  intro Y n c hm hh
  let s := Y.filter (fun y => n y ≠ 0)
  let Z := fun y => residual J δ (c y) (n y)
  have hn : ∀ y ∈ s, n y ≠ 0 := fun y hy => (mem_filter.mp hy).2
  have ht : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun l => Z i l * Z j l) ν :=
    fun i hi j hj => (hcov _ _ (hn i hi) (hn j hj) _ _).1
  have hm' (z : ℤ) : (s.filter fun y => n y = z).card ≤ h :=
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hh z)
  exact ⟨sq_int ht, signed H hD hd hM ((card_filter_le _ _).trans hm) hn hm' ht
    (fun i hi j hj => (hcov _ _ (hn i hi) (hn j hj) _ _).2)⟩

#print axioms moment_of_cov
end
end GN53.Full.Cond
