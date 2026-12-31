import Finish
open Finset
namespace GN53.Full
noncomputable section
open Pick Pick.Sharp
set_option maxHeartbeats 1300000

def τ (t : ℕ) := (1:ℝ)/(4*t^4)
def farRate (t : ℕ) := (1:ℝ)/(t-1+1/(t:ℝ)^2)+τ t
def scale (L t i : ℕ) := if i < L then (1:ℝ)/2 else τ t

theorem slack {t : ℕ} (h : 4 ≤ t) :
    0 < τ t ∧ τ t ≤ 1/4 ∧ 0 < farRate t ∧
    ((t:ℝ)-1)*farRate t < 1-2*τ t := by
  have ht : (4:ℝ) ≤ t := by exact_mod_cast h
  have hp : (0:ℝ) < t := by linarith
  have hden : 0 < (t:ℝ)-1+1/(t:ℝ)^2 := by
    have : 0 < 1/(t:ℝ)^2 := by positivity
    linarith
  unfold farRate τ
  refine ⟨by positivity,?_,by positivity,?_⟩
  · have h1 : (1:ℝ) ≤ (t:ℝ)^4 := one_le_pow₀ (by linarith)
    field_simp
    nlinarith
  · have hd : (0:ℝ) < ((t:ℝ)-1)*t^2+1 := by
      have : 0 < (t:ℝ)-1 := by linarith
      positivity
    field_simp
    rw [mul_comm ((t:ℝ)-1)] at hd
    field_simp
    nlinarith [show (0:ℝ) ≤ (t:ℝ)^4 by positivity]

variable (N : ℝ → Finset ℝ) (A : ℕ → Finset ℝ) (μ : ℕ → ℝ) (L t : ℕ)

def penalty (i : ℕ) : ℝ :=
  ((((A i).card:ℝ)-μ i)/(scale L t i*μ i))^2 +
  (((A i).card:ℝ) - (viable (farRate t) (Adj N) A μ L t i).card)/(τ t * μ i)

def loss : ℝ :=
  ∑ i ∈ range t, penalty N A μ L t i

def edgeLoss : ℝ :=
  ∑ j ∈ range L, ∑ i ∈ range j,
      16 * Pick.count (Adj N) (A i) (A j) / (μ i * μ j)

lemma drop_nonneg (i : ℕ) :
    0 ≤ ((A i).card:ℝ) - (viable (farRate t) (Adj N) A μ L t i).card := by
  exact sub_nonneg.mpr (by exact_mod_cast card_le_card (show
    viable (farRate t) (Adj N) A μ L t i ⊆ A i from filter_subset _ _))

lemma penalty_pos {i : ℕ} (h : 0 < μ i) : 0 ≤ penalty N A μ L t i := by
  unfold penalty
  have hn := drop_nonneg N A μ L t i
  unfold τ
  positivity

lemma loss_bound (ht : 4 ≤ t) (hm : ∀ i < t, 0 < μ i) (hl : loss N A μ L t < 1)
    {i : ℕ} (hi : i < t) :
    (1 - scale L t i - τ t) * μ i <
      (viable (farRate t) (Adj N) A μ L t i).card := by
  have hb := lt_of_le_of_lt (single_le_sum (f := penalty N A μ L t)
    (fun j hj => penalty_pos N A μ L t (hm j (mem_range.mp hj))) (mem_range.mpr hi)) hl
  have hτ := (slack ht).1
  have hμ := hm i hi
  have hσ : 0 < scale L t i := by unfold scale;split <;> positivity
  have hn := div_nonneg (drop_nonneg N A μ L t i) (mul_pos hτ hμ).le
  unfold penalty at hb
  have hp := (div_lt_iff₀ (mul_pos hτ hμ)).mp (lt_of_le_of_lt
    (le_add_of_nonneg_left (sq_nonneg _)) hb)
  have hd := lt_of_le_of_lt (le_add_of_nonneg_right hn) hb
  have hq := (abs_lt_of_sq_lt_sq' (by simpa using hd) (by norm_num : (0:ℝ) ≤ 1)).1
  have hlow := (lt_div_iff₀ (mul_pos hσ hμ)).mp hq
  linarith

lemma from_score {B : ℕ} {R P : Finset ℝ}
    (ht : 4 ≤ t) (hL : L ≤ t) (hm : ∀ i < t, 0 < μ i)
    (sub : ∀ i < t, A i ⊆ R) (f : Frame B t P A)
    (hl : loss N A μ L t < 1) (he : edgeLoss N A μ L < 1) :
    Nonempty (Pools B t N R P) := by
  refine ⟨⟨A,μ,L,farRate t,f,sub,hL,hm,?_,?_,he⟩⟩
  · intro i hi
    have hs : scale L t i ≤ 1/2 := by
      unfold scale
      split
      · exact le_rfl
      · linarith [(slack ht).2.1]
    have hx : 1/4 ≤ 1 - scale L t i - τ t := by linarith [(slack ht).2.1]
    refine lt_of_le_of_lt ?_ (loss_bound N A μ L t ht hm hl hi)
    linarith [mul_le_mul_of_nonneg_right hx (hm i hi).le]
  · intro j hj hj'
    have h := loss_bound N A μ L t ht hm hl hj
    rw [scale,ite_eq_right (not_lt.mpr hj'), show 1-τ t-τ t=1-2*τ t by ring] at h
    have hji : (j:ℝ)+1 ≤ t := by exact_mod_cast hj
    rw [← mul_assoc]
    exact lt_trans (mul_lt_mul_of_pos_right (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ) ≤ t-1)
        (slack ht).2.2.1.le) (slack ht).2.2.2) (hm j hj)) h

#print axioms from_score
end
end GN53.Full
