import Freq
import Cond
namespace GN53.Full.Freq
open MeasureTheory Finset Project
noncomputable section

def term (J : ℝ → Prop) (δ : ℝ) (n : ℤ) (c l : ℝ) : ℝ :=
  ind (J (c + l*n)) - δ

def Pair (ν : Measure ℝ) (J : ℝ → Prop) (δ : ℝ) : Prop :=
  ∀ n m : ℤ, n ≠ 0 → m ≠ 0 → ∀ c d : ℝ,
    Integrable (fun l => term J δ n c l * term J δ m d l) ν ∧
    (∫ l, term J δ n c l * term J δ m d l ∂ν) ≤ δ * kernel n.natAbs m.natAbs

theorem moment {ν : Measure ℝ} {J : ℝ → Prop} {δ D : ℝ} {M : ℕ}
    (H : Bound M D) (hD : 0 ≤ D) (hd : 0 ≤ δ) (hM : 0 < M)
    (hp : Pair ν J δ) (N h : ℕ) :
    Cond.Moment ν J δ (covBudget N M h δ D) N h := by
  intro Y n c hY hm
  let s := Y.filter fun i => n i ≠ 0
  let Z := fun i => term J δ (n i) (c i)
  have ha : ∀ i ∈ s, n i ≠ 0 := fun _ hi => (mem_filter.mp hi).2
  have hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) ν :=
    fun i hi j hj => (hp _ _ (ha i hi) (ha j hj) _ _).1
  have hm' : ∀ z, (s.filter fun i => n i = z).card ≤ h :=
    fun z => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hm z)
  exact ⟨sq_int hint, signed H hD hd hM ((card_filter_le _ _).trans hY) ha hm' hint
    (fun i hi j hj => (hp _ _ (ha i hi) (ha j hj) _ _).2)⟩

#print axioms moment
end
end GN53.Full.Freq
