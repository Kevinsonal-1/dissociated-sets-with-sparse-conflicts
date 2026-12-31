import Sieve
namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000
variable {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L i : ℕ} {s : Slopes} {e h : ℝ}

def base (t : ℕ) := (1:ℝ)/((t:ℝ)-1+1/(t:ℝ)^2)

theorem base_bound (ht : 4 ≤ t) (room : Room t D R.card) :
    0 ≤ base t ∧ base t ≤ 1 ∧ (D:ℝ) ≤ base t * R.card := by
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have hd : 1 ≤ (t:ℝ)-1+1/(t:ℝ)^2 := by
    linarith [show (0:ℝ) < 1/(t:ℝ)^2 by positivity]
  have hdp : 0 < (t:ℝ)-1+1/(t:ℝ)^2 := by linarith
  unfold base
  refine ⟨by positivity,(div_le_iff₀ hdp).mpr (by linarith),?_⟩
  unfold Room at room
  have hr := Nat.cast_le (α := ℝ) |>.mpr room
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ t)] at hr
  push_cast at hr
  rw [div_mul_eq_mul_div,le_div_iff₀ hdp]
  field_simp
  linarith only [hr]

def predicted (B : ℕ) (R : Finset ℝ) (i : ℕ) := density B i * R.card

structure Numeric (B F t L : ℕ) (R : Finset ℝ) (e h : ℝ) : Prop where
  err : ∀ j < t, 2*e + 2*h ≤ τ t * predicted B R j / 8
  zero : ∀ j < t, L ≤ j → (Cond.cap t:ℝ) ≤
    τ t * predicted B R j / 8 * width B t (eps B F) j

theorem half (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ht : 4 ≤ t) (hi : i < t) :
    predicted B R i / 2 ≤ ((marks B t e s R N).pool i).card := by
  have ee := abs_nonneg _ |>.trans (ok.main i hi)
  have hp : 0 ≤ predicted B R i := by unfold predicted density; positivity
  have hτ := mul_le_mul_of_nonneg_right (slack ht).2.1 hp
  have hl := lower ok hi
  change predicted B R i - e - 2*h ≤ _ at hl
  linarith [num.err i hi]

theorem mass (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ht : 4 ≤ t) (hb : 1 ≤ B) (hm : 10 ≤ R.card) (hi : i < t) :
    0 < ((marks B t e s R N).pool i).card := by
  have hp : 0 < predicted B R i / 2 := by
    have : 0 < R.card := by omega
    unfold predicted density radius
    positivity
  exact_mod_cast hp.trans_le (half ok num ht hi)

theorem load (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ins : Instance Q N D) (sub : R ⊆ Q) (ht : 4 ≤ t) (hr : Room t D R.card)
    {x : ℝ} (hx : x ∈ (marks B t e s R N).pool i) {j : ℕ} (hj : j < t) :
    ((Cond.neighbors N x ((marks B t e s R N).pool j)).card:ℝ) ≤
    base t * ((marks B t e s R N).pool j).card + τ t * predicted B R j / 8 := by
  obtain ⟨bp,bu,bd⟩ := base_bound ht hr
  have ee := abs_nonneg _ |>.trans (ok.main j hj)
  have hh := (Nat.cast_nonneg _).trans ok.gcd
  have l := lower ok hj
  change predicted B R j - e - 2*h ≤ _ at l
  have p : density B j * D ≤ base t * predicted B R j := by
    unfold predicted
    nlinarith only [mul_le_mul_of_nonneg_left bd
      (show 0 ≤ density B j by unfold density; positivity)]
  linarith only [upper ins sub hx hj,p,mul_le_mul_of_nonneg_left l bp,
    mul_le_mul_of_nonneg_right bu (show 0 ≤ e+2*h by linarith),num.err j hj]

theorem room (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ins : Instance Q N D) (sub : R ⊆ Q) (ht : 4 ≤ t) (hr : Room t D R.card)
    (hb : 1 ≤ B) {x : ℝ} (hx : x ∈ (marks B t e s R N).pool i)
    {j : ℕ} (hj : j < t) (hL : L ≤ j) :
    (Cond.cap t:ℝ) + (Cond.neighbors N x ((marks B t e s R N).pool j)).card *
        width B t (eps B F) j + τ t * (marks B t e s R N).mean F t j / 2 ≤
      farRate t * (marks B t e s R N).mean F t j := by
  have wd : 0 < width B t (eps B F) j := by
    have := eps_pos B F
    unfold width
    positivity
  have h₁ := mul_le_mul_of_nonneg_right (load ok num ins sub ht hr hx hj) wd.le
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (half ok num ht hj) (slack ht).1.le) wd.le
  unfold Marks.mean
  change _ ≤ (base t + τ t) * _
  linarith only [num.zero j hj hL,h₁,h₂]

#print axioms base_bound
#print axioms mass
#print axioms load
#print axioms room
end
end GN53.Full.Sieve
