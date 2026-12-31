import Uniform
import CondBox
namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Finset Project
open scoped Classical
set_option maxHeartbeats 1800000

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R} {x y η : ℝ}

def pulse (B t : ℕ) (η : ℝ) (i : ℕ) (r : ℝ) := ind (Cond.arc B t η i r)
lemma valid (B t : ℕ) (η : ℝ) (i : ℕ) : Test (pulse B t η i) := by
  refine ⟨?_,?_,?_⟩
  · have hf : Measurable (fun r : ℝ => Int.fract r) := measurable_fract
    exact Measurable.ite ((measurableSet_lt measurable_const hf).inter
      (measurableSet_le hf measurable_const)) measurable_const measurable_const
  · intro x
    unfold pulse ind
    split <;> simp
  · intro x n
    simp only [pulse,Cond.arc,Int.fract_add_intCast]

lemma emit (hx : x ∈ w.pool i) (t : ℕ) (η : ℝ) (z : ℝ × ℝ) :
    ind (x ∈ w.hits t η z i) = pulse B t η i (lin (w.a x) (w.b x) z) := by
  simp only [Marks.hits,mem_filter,hx,true_and]
  rfl

def err (w : Marks B R) (t : ℕ) (η : ℝ) (i _j : ℕ) (x y : ℝ) :=
  if w.a x * w.b y - w.b x * w.a y = 0 then width B t η i else 0

lemma hit_int (w : Marks B R) (t : ℕ) (η : ℝ) (i : ℕ) (x : ℝ) :
    Measurable (fun z => ind (x ∈ w.hits t η z i)) ∧
    ∀ z, |ind (x ∈ w.hits t η z i)| ≤ 1 := by
  refine ⟨Measurable.ite (Cond.measurable_hit _ _ _ _ _) measurable_const measurable_const,?_⟩
  intro z
  unfold ind
  split <;> simp

theorem correlation (hx : x ∈ w.pool i) (hy : y ∈ w.pool j)
    (wi : 0 ≤ width B t η i) (wj : 0 ≤ width B t η j)
    (px : (∫ z, ind (x ∈ w.hits t η z i) ∂square) = width B t η i)
    (py : (∫ z, ind (y ∈ w.hits t η z j) ∂square) = width B t η j) :
    (∫ z, ind (x ∈ w.hits t η z i) * ind (y ∈ w.hits t η z j) ∂square) ≤
      width B t η i * width B t η j + err w t η i j x y := by
  unfold err
  split
  next he =>
    obtain ⟨m,h⟩ := hit_int w t η i x
    obtain ⟨n,k⟩ := hit_int w t η j y
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg wi wj))
    rw [← px]
    refine integral_mono (integr (m.mul n) ?_) (integr m h) ?_
    · intro z
      rw [abs_mul]
      simpa using mul_le_mul (h z) (k z) (abs_nonneg _) zero_le_one
    · intro z
      simp only [ind]
      split_ifs <;> norm_num
  next he =>
    have nx : (w.a x,w.b x) ≠ (0,0) := by
      intro e
      simp only [Prod.mk.injEq] at e
      simp [e.1,e.2] at he
    have ny : (w.a y,w.b y) ≠ (0,0) := by
      intro e
      simp only [Prod.mk.injEq] at e
      simp [e.1,e.2] at he
    simp only [emit hx t η,emit hy t η,add_zero] at px py ⊢
    rw [uniform (valid _ _ _ _) nx] at px
    rw [uniform (valid _ _ _ _) ny] at py
    rw [independent (valid _ _ _ _) (valid _ _ _ _) he,px,py]
#print axioms correlation
end
end GN53.Full.Torus
