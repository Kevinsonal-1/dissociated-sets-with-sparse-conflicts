import Freq
namespace GN53.Full.Freq
open Finset
noncomputable section
variable {ι : Type*} {s : Finset ι} {K : ι → ι → ℝ} {x : ι → ℝ}
    {w r z A ε : ℝ}

/-- The diagonal is removed from K. y retains all coordinates except the
largest one. We keep the Young parameter free for the two regimes. -/
theorem off_diag [DecidableEq ι] (h : ι)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hd : K h h = 0)
    (hw : 0 ≤ w) (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ w)
    (ht : ∑ i ∈ s, (x i)^2 ≤ 1)
    (hm : ∑ i ∈ s.erase h, (x i)^2 ≤ r)
    (z : ℝ) :
    z * (∑ i ∈ s, ∑ j ∈ s, K i j * (x i * x j)) ≤ w * (r + z^2) := by
  let y := fun i => if i = h then 0 else x i
  let f := fun i j => K i j * ((y i)^2 + z^2 * (x j)^2)
  have hy : ∑ i ∈ s, (y i)^2 ≤ r := by
    have e : (∑ i ∈ s.erase h, (y i)^2) = ∑ i ∈ s, (y i)^2 := by
      by_cases hh : h ∈ s
      · have hyh : (y h)^2 = 0 := by simp [y]
        refine Eq.trans ?_ (sum_erase_add s (fun i => (y i)^2) hh)
        change _ = (∑ i ∈ s.erase h, (y i)^2) + (y h)^2
        rw [hyh,add_zero]
      · rw [erase_eq_of_notMem hh]
    rw [← e]
    refine le_trans (sum_le_sum fun i hi => ?_) hm
    simp [y,(mem_erase.mp hi).1]
  have aux (a : ι → ℝ) :
      ∑ i ∈ s, ∑ j ∈ s, K i j * (a i)^2 ≤ w * ∑ i ∈ s, (a i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have hf : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ w * (r + z^2) := by
    simp only [f, mul_add, sum_add_distrib]
    have e : (∑ i ∈ s, ∑ j ∈ s, K i j * (z^2 * (x j)^2)) =
        z^2 * ∑ i ∈ s, ∑ j ∈ s, K i j * (x i)^2 := by
      rw [sum_comm]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring
    rw [e]
    nlinarith only [(aux y).trans (mul_le_mul_of_nonneg_left hy hw),
      mul_le_mul_of_nonneg_left ((aux x).trans (mul_le_mul_of_nonneg_left ht hw)) (sq_nonneg z)]
  have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      2 * (z * (K i j * (x i * x j))) ≤ f i j + f j i := by
    unfold f
    rw [hs j i]
    by_cases ei : i = h
    · by_cases ej : j = h
      · simp [ei,ej,hd]
      · have ey : y j = x j := by simp [y,ej]
        rw [ey]
        nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (x j - z*x i)),
          mul_nonneg (hn i hi j hj) (sq_nonneg (y i)), mul_nonneg (hn i hi j hj) (sq_nonneg (z*x j))]
    · have ey : y i = x i := by simp [y,ei]
      rw [ey]
      nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (x i - z*x j)),
        mul_nonneg (hn i hi j hj) (sq_nonneg (y j)), mul_nonneg (hn i hi j hj) (sq_nonneg (z*x i))]
  have hsum := sum_le_sum fun i hi => sum_le_sum (hp i hi)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have he : (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j := sum_comm
  rw [he] at hsum
  linarith only [hsum,hf]

#print axioms off_diag
/-- Local factor for a large prime. In the first regime the diagonal
deficit absorbs the entire off-diagonal sum. In the second it absorbs
all but a quadratic error. -/
theorem local_factor [DecidableEq ι] (h : ι)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hd : K h h = 0)
    (hw : 0 < w) (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ w)
    (ht : ∑ i ∈ s, (x i)^2 ≤ 1)
    (hm : ∑ i ∈ s.erase h, (x i)^2 ≤ r)
    (hA : 0 < A)
    (gap : ((∑ i ∈ s, (x i)^2) + ε*r/4 ≤ 1 ∧ 0 < r ∧ 8*w ≤ ε*Real.sqrt r) ∨
      (∑ i ∈ s, (x i)^2) + A*r/4 ≤ 1) :
    (∑ i ∈ s, (x i)^2) + (∑ i ∈ s, ∑ j ∈ s, K i j * (x i * x j)) ≤ 1 + 4*w^2/A := by
  have hbound := off_diag h hn hs hd hw.le hr ht hm
  rcases gap with ⟨hg,hp,he⟩|hg
  · have hz := Real.sqrt_pos.mpr hp
    have hh := hbound (Real.sqrt r)
    rw [Real.sq_sqrt hp.le] at hh
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 4*w^2/A))
    apply le_of_mul_le_mul_left _ hz
    linarith only [hh, mul_le_mul_of_nonneg_right he hp.le, mul_le_mul_of_nonneg_left hg hz.le]
  · have hh := hbound (4*w/A)
    field_simp at hh ⊢
    linarith only [hh, mul_le_mul_of_nonneg_left hg hA.le]

#print axioms local_factor
/-- Input x_i^2 = p_i^(1+ε) for the diagonal. -/
theorem diagonal_gap [DecidableEq ι] {p : ι → ℝ} {b : ℝ} {h : ι}
    (hh : h ∈ s) (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    (he : 0 ≤ ε) (hx : ∀ i ∈ s, (x i)^2 = p i ^ (1 + ε))
    (hb : ∀ i ∈ s.erase h, p i ≤ b) (ha : b^ε ≤ 1 - A/4) :
    (∑ i ∈ s, (x i)^2) + A * (∑ i ∈ s.erase h, p i)/4 ≤ 1 := by
  have hu : p h ≤ 1 := (single_le_sum hp hh).trans_eq ht
  have hh' : (x h)^2 ≤ p h := by
    rw [hx h hh,Real.rpow_add_of_nonneg (hp h hh) (by norm_num) he, Real.rpow_one]
    exact mul_le_of_le_one_right (hp h hh) (Real.rpow_le_one (hp h hh) hu he)
  have hr : (∑ i ∈ s.erase h, (x i)^2) ≤ (∑ i ∈ s.erase h, p i) * (1 - A/4) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := (mem_erase.mp hi).2
    rw [hx i hi', Real.rpow_add_of_nonneg (hp i hi') (by norm_num) he, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (hp i hi') (hb i hi) he).trans ha)
      (hp i hi')
  have e := sum_erase_add s p hh
  rw [ht] at e
  rw [← sum_erase_add s (fun i => (x i)^2) hh]
  linarith only [hh', hr, e]

#print axioms diagonal_gap
end
end GN53.Full.Freq
