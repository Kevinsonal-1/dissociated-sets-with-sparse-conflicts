import Directed
import SieveRoom
namespace GN53.Full.Ledger
noncomputable section
open Finset Project Sieve
open scoped Classical
set_option maxHeartbeats 2200000
variable {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L i j : ℕ}
  {s : Slopes} {e h : ℝ}

def floorMass (B F t : ℕ) (R : Finset ℝ) (i : ℕ) :=
  predicted B R i / 2 * width B t (eps B F) i

lemma width_pos (hb : 1 ≤ B) (F t i : ℕ) : 0 < width B t (eps B F) i := by
  have := eps_pos B F
  unfold width
  positivity

lemma pos (hb : 1 ≤ B) (F t i : ℕ) (hm : 10 ≤ R.card) : 0 < floorMass B F t R i := by
  apply mul_pos _ (width_pos hb F t i)
  have : 0 < R.card := by omega
  unfold predicted Sieve.density radius
  positivity

lemma floor_le (hb : 1 ≤ B) (ht : 4 ≤ t) (ok : Success B t e h s R N)
    (nu : Numeric B F t L R e h) (hi : i < t) :
    floorMass B F t R i ≤ (marks B t e s R N).mean F t i :=
  mul_le_mul_of_nonneg_right (Sieve.half ok nu ht hi) (width_pos hb F t i).le

lemma edges_bound (ins : Instance Q N D) (sub : R ⊆ Q) (ht : 4 ≤ t) (hr : Room t D R.card)
    (ok : Success B t e h s R N) (nu : Numeric B F t L R e h) (i : ℕ) (hj : j < t) :
    let w := marks B t e s R N
    Pick.count (Adj N) (w.pool i) (w.pool j) ≤
      (w.pool i).card * (farRate t * (w.pool j).card) := by
  intro w
  unfold Pick.count
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have eq : (∑ y ∈ w.pool j, Pick.edge (Adj N) x y) =
      ((Cond.neighbors N x (w.pool j)).card:ℝ) := by
    unfold Cond.neighbors
    rw [show ∀ T : Finset ℝ, (T.card:ℝ) = ∑ _y ∈ T, (1:ℝ) from fun T => by simp,sum_filter]
    apply sum_congr rfl
    intro y _
    unfold Pick.edge
    split_ifs <;> rfl
  rw [eq]
  have hh : predicted B R j / 2 ≤ ((w.pool j).card:ℝ) := Sieve.half ok nu ht hj
  have hl : ((Cond.neighbors N x (w.pool j)).card:ℝ) ≤
      base t * (w.pool j).card + τ t * predicted B R j / 8 := Sieve.load ok nu ins sub ht hr hx hj
  change _ ≤ (base t + τ t)*_
  linarith only [hl,mul_le_mul_of_nonneg_left hh (slack ht).1.le,
    mul_nonneg (slack ht).1.le (Nat.cast_nonneg (α:=ℝ) (w.pool j).card)]

def limit (μ E : ℕ → ℝ) (L t : ℕ) (q : ℝ) : ℝ :=
  (∑ i ∈ range t, (E i / (scale L t i * μ i)^2 + (t:ℝ)*q/τ t)) +
  ∑ j ∈ range L, ∑ i ∈ range j, 16 * (farRate t + E i / (μ i * μ j))

lemma budget_le {w : Marks B R} {μ E : ℕ → ℝ} {q : ℝ}
    (cut : L ≤ t) (ht : 4 ≤ t)
    (hp : ∀ i < t, 0 < μ i)
    (hw : ∀ i < t, μ i ≤ w.mean F t i)
    (hd : ∀ i, 0 ≤ width B t (eps B F) i)
    (hE : ∀ i, 0 ≤ E i)
    (k : ℕ → ℕ → ℝ → ℝ → ℝ)
    (cost : ∀ i j, pairs (k i j) (w.pool i) (w.pool j) ≤ E i)
    (edge : ∀ i, ∀ j < t, Pick.count (Adj N) (w.pool i) (w.pool j) ≤
         (w.pool i).card * (farRate t * (w.pool j).card)) :
    budget (w.mean F t) (fun i => pairs (k i i) (w.pool i) (w.pool i))
      (costs w F t N k) L t q ≤ limit μ E L t q := by
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    apply add_le_add_left
    have hs : 0 < scale L t i := by unfold scale; split; norm_num; exact (slack ht).1
    have hl := mul_pos hs (hp i h)
    have hle := mul_le_mul_of_nonneg_left (hw i h) hs.le
    exact (div_le_div_of_nonneg_right (cost i i) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (hE i) (pow_pos hl 2) (pow_le_pow_left₀ hl.le hle 2))
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro i hi
  have hj' := (mem_range.mp hj).trans_le cut
  have hi' := (mem_range.mp hi).trans hj'
  have pl := mul_pos (hp i hi') (hp j hj')
  have hl := mul_le_mul (hw i hi') (hw j hj') (hp j hj').le ((hp i hi').trans_le (hw i hi')).le
  have pp := pl.trans_le hl
  have hm : costs w F t N k i j ≤
      farRate t * (w.mean F t i * w.mean F t j) + E i := by
    unfold costs Marks.mean
    refine (add_le_add (mul_le_mul_of_nonneg_left (edge i j hj') (mul_nonneg (hd i) (hd j)))
      (cost i j)).trans_eq ?_
    ring
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (div_le_div_of_nonneg_right hm pp.le).trans ?_
  rw [add_div,mul_div_cancel_right₀ _ pp.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (hE _) pl hl)

#print axioms budget_le
#print axioms edges_bound
end
end GN53.Full.Ledger
