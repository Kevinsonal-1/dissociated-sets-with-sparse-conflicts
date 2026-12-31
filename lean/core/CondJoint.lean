import Cond
import Projection
namespace GN53.Full.Cond
noncomputable section
open Finset MeasureTheory Project
open scoped Classical

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

def arc (B t : ℕ) (η : ℝ) (j : ℕ) (r : ℝ) :=
  B*(∑ k ∈ range j, target B t η k) < Int.fract r ∧ Int.fract r ≤ target B t η j

def cap (t : ℕ) := (6*t^12+1)*9

structure Geometry (w : Marks B R) (t : ℕ) : Prop where
  dist : spaced R
  slope : 1/8 ≤ w.u
  band : ∃ X : ℝ, 8 ≤ X ∧ ∀ y ∈ R, X ≤ y ∧ y ≤ 2*X
  gcd : ∀ i < t, ∀ x ∈ w.pool i, Int.gcd (w.a x) (w.b x) ≤ t^12

lemma Geometry.bound (g : Geometry w t) (hB : 1 ≤ B) (hi : i < t) (hx : x ∈ w.pool i)
    (j : ℕ) (N : ℝ → Finset ℝ) (k : ℤ) :
    ((neighbors N x (w.pool j)).filter fun y => freq w.a w.b x y = k).card ≤ cap t := by
  obtain ⟨X,hX,h⟩ := g.band
  have hr (l : ℕ) (y) (hy : y ∈ w.pool l) : |(w.a y:ℝ)-w.u*y| ≤ 1/2 := by
    refine (w.ha l y hy).trans ?_
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
    unfold radius
    have he : (4:ℝ) ≤ 4*B*((l:ℝ)+1)*((l:ℝ)+2) := by
      have : (4:ℝ) ≤ 4*B*((l:ℝ)+1) := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hu := g.slope
  have hx' := h x (w.inside i hx)
  have huX : 1 ≤ w.u * X := by nlinarith
  have hh : (1:ℝ)/2 ≤ w.a x := by nlinarith [(abs_le.mp (hr i x hx)).1]
  have hx0 : (0:ℝ) < w.a x := by linarith
  have sub : neighbors N x (w.pool j) ⊆ w.pool j := filter_subset _ _
  have sy := sub.trans (w.inside j)
  refine (mult_bound (fun y hy z hz => g.dist y (sy hy) z (sy hz)) hu
    (by exact_mod_cast hx0) ?_ (fun y hy => hr j y (sub hy)) k).trans ?_
  rotate_left
  · unfold cap
    have := g.gcd i hi x hx
    omega
  intro y hy
  have hy' := h y (sy hy)
  have h1 := (abs_le.mp (hr j y (sub hy))).1
  have h2 := (abs_le.mp (hr j y (sub hy))).2
  have h3 := (abs_le.mp (hr i x hx)).1
  have e : (0:ℝ) ≤ w.a y ∧ (w.a y:ℝ) ≤ 6*w.a x := by constructor <;> nlinarith
  exact_mod_cast e

def jointInd (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (i j : ℕ) (p : ℝ × ℝ) :=
  ind (x ∈ w.hits t η p i ∧ overload N (w.hits t η) μ t x j p)

structure Input (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (j : ℕ) (ν : Measure ℝ) (W q : ℝ) : Prop where
  pos : 0 < μ j
  width_nn : 0 ≤ width B t η j
  moment : Moment ν (arc B t η j) (width B t η j) W R.card (cap t)
  room : (cap t:ℝ) + (neighbors N x (w.pool j)).card * width B t η j +
      τ t * μ j / 2 ≤ farRate t * μ j
  variance : W ≤ q * (τ t * μ j / 2)^2

lemma fiber (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (h : Input w N μ t η x j ν W q)
    (p : ℝ × ℝ) :
    (∫ l, jointInd w N μ t η x i j (shift w.a w.b x p l) ∂ν) ≤
      q * ind (x ∈ w.hits t η p i) := by
  let Y := neighbors N x (w.pool j)
  have sy : Y ⊆ R := (filter_subset _ _).trans (w.inside j)
  have mult := g.bound hB hi hx j N
  obtain ⟨hint,hvar⟩ := h.moment Y (freq w.a w.b x) (phase w.a w.b p)
    (card_le_card sy) mult
  have src (l : ℝ) : x ∈ w.hits t η (shift w.a w.b x p l) i ↔ x ∈ w.hits t η p i := by
    simp only [Marks.hits,mem_filter,show w.raw (shift w.a w.b x p l) x = w.raw p x
      from fixed w.a w.b x p l]
  by_cases he : x ∈ w.hits t η p i
  · rw [show ind (x ∈ w.hits t η p i) = 1 by simp [ind,he],mul_one]
    unfold jointInd
    apply cheb (half_pos (mul_pos (slack ht).1 h.pos)) hint (hvar.trans h.variance)
    intro l hl
    have ho := hl.2
    unfold overload at ho
    have ee : w.hits t η (shift w.a w.b x p l) j =
        (w.pool j).filter (fun y => arc B t η j (phase w.a w.b (shift w.a w.b x p l) y)) := by
      ext y
      unfold Marks.hits
      exact Iff.trans (@Finset.mem_filter _ _ _ _ y)
        (Iff.trans (by exact Iff.rfl) (@Finset.mem_filter _ (fun z => arc B t η j
          (phase w.a w.b (shift w.a w.b x p l) z)) _ (w.pool j) y).symm)
    rw [ee,load_eq N x (w.pool j) (arc B t η j) w.a w.b p l] at ho
    have hb := count_bound (mult 0) (phase w.a w.b p) (arc B t η j) h.width_nn l
    unfold Y at *
    linarith only [ho,hb,h.room]
  · simp [jointInd,src,he,ind]

theorem joint (p : Avg (ℝ × ℝ)) (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (h : Input w N μ t η x j ν W q)
    (hit : p.E (fun z => ind (x ∈ w.hits t η z i)) = width B t η i)
    (law : p.E (jointInd w N μ t η x i j) =
      p.E (fun z => ∫ l, jointInd w N μ t η x i j (shift w.a w.b x z l) ∂ν)) :
    p.E (fun z => ind (x ∈ w.hits t η z i ∧ overload N (w.hits t η) μ t x j z)) ≤
      width B t η i * q := by
  change p.E (jointInd w N μ t η x i j) ≤ _
  rw [law, mul_comm, ← hit, ← p.mul]
  exact p.mono (fiber g hB ht hi hx h)

#print axioms Geometry.bound
#print axioms joint
end
end GN53.Full.Cond
