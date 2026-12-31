import Projection
import Project
namespace GN53.Full
noncomputable section
open Finset Project
set_option maxHeartbeats 2000000

def eps (B F : ℕ) : ℝ := 1/(16*(2*(B:ℝ)+1)^F)
lemma eps_pos (B F : ℕ) : 0 < eps B F := by unfold eps; positivity
lemma eps_small (B F : ℕ) : eps B F ≤ 1 := by
  have : (1:ℝ) ≤ (2*(B:ℝ)+1)^F := one_le_pow₀ (by simp)
  unfold eps
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma offset_cost {B F : ℕ} {P : Finset ℝ} (hp : P.card ≤ (2*B+1)^F) :
    P.card * (2*eps B F) ≤ 1/8 := by
  have ht : (P.card:ℝ) ≤ (2*(B:ℝ)+1)^F := by exact_mod_cast hp
  unfold eps
  field_simp
  linarith

variable {B t F : ℕ} {R P : Finset ℝ} {N : ℝ → Finset ℝ}

def Marks.mean (w : Marks B R) (F t i : ℕ) :=
  ((w.pool i).card:ℝ)*width B t (eps B F) i

/-- A finite list of moment inequalities on one common law of the two phases. -/
structure Moments (N : ℝ → Finset ℝ) (P : Finset ℝ) (F t : ℕ) (w : Marks B R) where
  p : Avg (ℝ × ℝ)
  v : ℕ → ℝ
  e : ℕ → ℕ → ℝ
  L : ℕ
  q : ℝ
  cut : L ≤ t
  hq : 0 ≤ q
  mass : ∀ i < t, 0 < (w.pool i).card
  off : ∀ s ∈ P, p.E (fun ω => ind (w.bad (eps B F) s ω)) ≤ 2*eps B F
  var : ∀ i < t, p.E (fun ω =>
      (((w.hits t (eps B F) ω i).card:ℝ)-w.mean F t i)^2) ≤ v i
  edges : ∀ j < L, ∀ i < j, p.E (fun ω =>
    Pick.count (Adj N) (w.hits t (eps B F) ω i) (w.hits t (eps B F) ω j)) ≤ e i j
  joint : ∀ i < t, ∀ x ∈ w.pool i, ∀ j < t, L ≤ j → i < j →
      p.E (fun ω => ind (x ∈ w.hits t (eps B F) ω i ∧
        overload N (w.hits t (eps B F)) (w.mean F t) t x j ω)) ≤ width B t (eps B F) i*q
  cost : budget (w.mean F t) v e L t q < 7/8

theorem of_moments (hb : 1 ≤ B) (ht : 4 ≤ t) (hp : P.card ≤ (2*B+1)^F)
    {w : Marks B R} (law : Moments N P F t w) :
    Nonempty (Pools B t N R P) := by
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have hw (i : ℕ) : 0 < width B t (eps B F) i := by
    have := eps_pos B F
    unfold width
    positivity
  apply pools_of_moments law.p (V := w.hits t (eps B F))
    (μ:=w.mean F t) (bad:=w.bad (eps B F)) ht law.cut ?_ ?_
    (w.frame hb (eps_pos B F) (eps_small B F)) law.off law.var
    (q:=law.q) ?_ law.edges
  · linarith only [law.cost,offset_cost hp]
  · intro i hi
    exact mul_pos (by exact_mod_cast law.mass i hi) (hw i)
  · intro ω i _ x hx
    exact w.inside i (mem_filter.mp hx).1
  · intro i hi
    exact drop_bound law.p (A:=w.pool) (δ:=width B t (eps B F))
      (fun _ => filter_subset _ _) rfl (mul_nonneg (hw i).le law.hq) (law.joint i hi)

def MomentSupply (B : ℕ) := ∀ F : ℕ, ∃ K t₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ), Instance Q N D →
    ∀ R ⊆ Q, ∀ P : Finset ℝ, P.card ≤ (2*B+1)^F →
    ∀ t ≥ t₀, K*(B+1)^t ≤ R.card → Room t D R.card →
      ∃ w : Marks B R, Nonempty (Moments N P F t w)

theorem supply_of_moments (hb : 1 ≤ B) (h : MomentSupply B) : Supply B := by
  intro f
  obtain ⟨K,t₀,hK,h⟩ := h f
  refine ⟨K,max 4 t₀,hK,?_⟩
  intro Q N D ins R hR P hP t ht hm hr
  obtain ⟨w,⟨law⟩⟩ := h Q N D ins R hR P hP t (le_of_max_le_right ht) hm hr
  exact of_moments hb (le_of_max_le_left ht) hP law

theorem full_of_moments (hb : 1 ≤ B) (C : ℕ) (h : MomentSupply B) :
    Reduction B C := chain hb C (supply_of_moments hb h)

#print axioms full_of_moments
end
end GN53.Full
