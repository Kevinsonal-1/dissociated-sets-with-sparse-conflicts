import CondGeom
import Project

namespace GN53.Full.Cond
noncomputable section
open Finset MeasureTheory Project
open scoped Classical

def phase (a b : ℝ → ℤ) (p : ℝ × ℝ) (y : ℝ) : ℝ := p.1*a y + p.2*b y
def shift (a b : ℝ → ℤ) (x : ℝ) (p : ℝ × ℝ) (l : ℝ) : ℝ × ℝ :=
  (p.1 - l*b x, p.2 + l*a x)

lemma shifted (a b : ℝ → ℤ) (x y : ℝ) (p : ℝ × ℝ) (l : ℝ) :
    phase a b (shift a b x p l) y = phase a b p y + l*freq a b x y := by
  simp only [phase,shift,freq,Int.cast_sub,Int.cast_mul]
  ring

lemma fixed (a b : ℝ → ℤ) (x : ℝ) (p : ℝ × ℝ) (l : ℝ) :
    phase a b (shift a b x p l) x = phase a b p x := by
  rw [shifted]
  simp [freq,mul_comm]

def centered (Y : Finset ℝ) (n : ℝ → ℤ) (c : ℝ → ℝ)
    (J : ℝ → Prop) (δ l : ℝ) :=
  ∑ y ∈ Y.filter (fun y => n y ≠ 0), (ind (J (c y + l*n y)) - δ)

/-- The frequency input is uniform in the translates, with zero removed. -/
def Moment (ν : Measure ℝ) (J : ℝ → Prop) (δ W : ℝ) (m h : ℕ) : Prop :=
  ∀ (Y : Finset ℝ) (n : ℝ → ℤ) (c : ℝ → ℝ), Y.card ≤ m →
    (∀ k : ℤ, (Y.filter fun y => n y = k).card ≤ h) →
    Integrable (fun l => (centered Y n c J δ l)^2) ν ∧
    (∫ l, (centered Y n c J δ l)^2 ∂ν) ≤ W

lemma count_bound {Y : Finset ℝ} {n : ℝ → ℤ} {h : ℕ}
    (hz : (Y.filter fun y => n y = 0).card ≤ h)
    (c : ℝ → ℝ) (J : ℝ → Prop) {δ : ℝ} (hd : 0 ≤ δ) (l : ℝ) :
    (∑ y ∈ Y, ind (J (c y + l*n y))) ≤ h + Y.card * δ + centered Y n c J δ l := by
  let f := fun y => ind (J (c y + l*n y))
  have z : ∑ y ∈ Y.filter (fun y => n y = 0), f y ≤ (h:ℝ) := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_
    · intro y _
      unfold f ind
      split <;> norm_num
    · simpa using (show ((Y.filter fun y => n y = 0).card:ℝ) ≤ h by exact_mod_cast hz)
  have hn : ((Y.filter fun y => n y ≠ 0).card:ℝ) ≤ Y.card := by
    exact_mod_cast card_filter_le Y (fun y => n y ≠ 0)
  have e := sum_filter_add_sum_filter_not Y (fun y => n y = 0) f
  change (∑ y ∈ Y, f y) ≤ _
  rw [← e]
  unfold centered
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold f at *
  simp only [ne_eq] at *
  linarith [mul_le_mul_of_nonneg_right hn hd]

lemma cheb {ν : Measure ℝ} {Z : ℝ → ℝ} {P : ℝ → Prop} {r q : ℝ}
    (hr : 0 < r) (hint : Integrable (fun l => (Z l)^2) ν)
    (hvar : (∫ l, (Z l)^2 ∂ν) ≤ q*r^2) (ht : ∀ l, P l → r ≤ Z l) :
    (∫ l, ind (P l) ∂ν) ≤ q := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  rw [← integral_mul_const]
  refine le_trans ?_ hvar
  by_cases hi : Integrable (fun l => ind (P l) * r^2) ν
  · apply integral_mono hi hint
    intro l
    by_cases e : P l
    · simpa [ind,e] using (pow_le_pow_left₀ hr.le (ht l e) 2)
    · simp [ind,e,sq_nonneg]
  · rw [integral_undef hi]
    exact integral_nonneg fun _ => sq_nonneg _

def neighbors (N : ℝ → Finset ℝ) (x : ℝ) (U : Finset ℝ) :=
  U.filter fun y => x ≠ y ∧ (Adj N x y ∨ Adj N y x)

lemma load_eq (N : ℝ → Finset ℝ) (x : ℝ) (U : Finset ℝ)
    (J : ℝ → Prop) (a b : ℝ → ℤ) (p : ℝ × ℝ) (l : ℝ) :
    (∑ y ∈ U.filter (fun y => J (phase a b (shift a b x p l) y)), Pick.edge (Adj N) x y) =
    ∑ y ∈ neighbors N x U, ind (J (phase a b p y + l*freq a b x y)) := by
  unfold neighbors
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro y _
  rw [shifted]
  unfold Pick.edge ind
  split <;> split <;> simp_all

#print axioms load_eq
#print axioms cheb
end
end GN53.Full.Cond
