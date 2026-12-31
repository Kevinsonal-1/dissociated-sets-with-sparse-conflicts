import Cross
import ProjectOffset
import CondHit
import FreqMoment
namespace GN53.Full
noncomputable section
open Finset Project MeasureTheory
set_option maxHeartbeats 2500000
variable {B F t : ℕ} {R P : Finset ℝ} {N : ℝ → Finset ℝ} {w : Marks B R}

/-- The one dimensional arc covariance, without dependence on the pool. -/
def ArcEstimate (B : ℕ) := ∀ F t j : ℕ, j < t →
  Freq.Pair Torus.unit (Cond.arc B t (eps B F) j) (width B t (eps B F) j)

/-- A deterministic certificate on the rounded marks. No selected phase or
selected output points appear in this predicate. -/
structure Plan (N : ℝ → Finset ℝ) (F t : ℕ) (w : Marks B R) where
  L : ℕ
  q : ℝ
  M : ℕ
  D : ℝ
  cut : L ≤ t
  hq : 0 ≤ q
  hm : 0 < M
  hd : 0 ≤ D
  bound : Freq.Bound M D
  geom : Cond.Geometry w t
  mass : ∀ i < t, 0 < (w.pool i).card
  room : ∀ i < t, ∀ x ∈ w.pool i, ∀ j < t, L ≤ j → i < j →
    (Cond.cap t:ℝ) + (Cond.neighbors N x (w.pool j)).card * width B t (eps B F) j +
        τ t * w.mean F t j / 2 ≤ farRate t * w.mean F t j
  tail : ∀ j < t, L ≤ j →
    Freq.covBudget R.card M (Cond.cap t) (width B t (eps B F) j) D ≤
      q * (τ t * w.mean F t j / 2)^2
  small : budget (w.mean F t)
      (fun i => pairs (Torus.err w t (eps B F) i i) (w.pool i) (w.pool i))
      (costs w F t N (Torus.err w t (eps B F))) L t q < 7/8

theorem Plan.build (pl : Plan N F t w) (hb : 1 ≤ B) (ht : 4 ≤ t)
    (hp : P.card ≤ (2*B+1)^F) (arc : ArcEstimate B) :
    Nonempty (Pools B t N R P) := by
  have wd (i : ℕ) : 0 < width B t (eps B F) i := by
    have : (0:ℝ) < B := by exact_mod_cast hb
    have := eps_pos B F
    unfold width
    positivity
  have hit (i : ℕ) (hi : i < t) (x : ℝ) (hx : x ∈ w.pool i) :
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) ∂Torus.square) = width B t (eps B F) i :=
    pl.geom.hit hb hi hx (eps_pos B F) (eps_small B F)
  refine square_pools w hb ht hp pl.cut pl.hq pl.mass hit (Torus.err w t (eps B F))
    ?_ ?_ ?_ pl.small
  · intro i j x y
    unfold Torus.err
    split
    · exact (wd i).le
    · exact le_rfl
  · intro j hj i hi x hx y hy
    have hi' : i < t := by omega
    exact Torus.correlation hx hy (wd i).le (wd j).le (hit i hi' x hx) (hit j hj y hy)
  intro i hi x hx j hj hL hij
  have hin : Cond.Input w N (w.mean F t) t (eps B F) x j Torus.unit
      (Freq.covBudget R.card pl.M (Cond.cap t) (width B t (eps B F) j) pl.D) pl.q :=
    ⟨mul_pos (by exact_mod_cast pl.mass j hj) (wd j), (wd j).le,
     Freq.moment pl.bound pl.hd (wd j).le pl.hm (arc F t j hj) _ _,
     pl.room i hi x hx j hj hL hij,pl.tail j hj hL⟩
  exact Cond.joint_box pl.geom hb ht hi hx (eps_pos B F) (eps_small B F) hin

def Rounding (B : ℕ) := ∀ F : ℕ, ∃ K t₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ), Instance Q N D →
    ∀ R ⊆ Q, ∀ t ≥ t₀, K*(B+1)^t ≤ R.card → Room t D R.card →
      ∃ w : Marks B R, Nonempty (Plan N F t w)

theorem expansion_of_plan (hb : 1 ≤ B) (arc : ArcEstimate B) (h : Rounding B) :
    Expansion B := by
  apply expand_of_supply hb
  intro F
  obtain ⟨K,t₀,hK,h⟩ := h F
  refine ⟨K,max 4 t₀,hK,?_⟩
  intro Q N D ins R hR P hP t ht hm hr
  obtain ⟨w,⟨pl⟩⟩ := h Q N D ins R hR t (le_of_max_le_right ht) hm hr
  exact pl.build hb (le_of_max_le_left ht) hP arc

theorem reduction_of_plan (hb : 1 ≤ B) (C : ℕ) (arc : ArcEstimate B) (h : Rounding B) :
    Reduction B C := reduce hb C (expansion_of_plan hb arc h)

#print axioms Plan.build
#print axioms expansion_of_plan
#print axioms reduction_of_plan
end
end GN53.Full
