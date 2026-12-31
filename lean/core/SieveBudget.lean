import SieveLow
namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 3000000
variable {B F t i j L : ℕ} {R : Finset ℝ} {A : ℝ}

lemma ratio (hb : 1 ≤ B) (hm : 10 ≤ R.card) (hi : i < j) :
    E B F t R i / (floorMass B F t R i * floorMass B F t R j) ≤
      E B F t R j / (floorMass B F t R j)^2 := by
  have hp := pos hb F t i hm
  have hp' := pos hb F t j hm
  have wi := width_pos hb F t i
  have wj := width_pos hb F t j
  have hd : density B j ≤ density B i := by
    unfold density radius
    gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity),sq]
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp'.le
  unfold E floorMass predicted
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ width B t (eps B F) i *
    width B t (eps B F) j * (R.card:ℝ)^2 by positivity)]

lemma high {w m M H u : ℝ}
    (hw : 0 ≤ w) (hm : M ≤ m) (hp : 0 < M) (hh : 0 ≤ H) (ha : 1 ≤ A)
    (ht : Freq.covBudget m M H w A ≤ penalty t * (u/2)^2) (hu : 0 < u) :
    w * (32256*m) / u^2 ≤ 8064*penalty t := by
  have mp := hp.trans_le hm
  have h : w*m ≤ Freq.covBudget m M H w A := by
    unfold Freq.covBudget
    have hg : 1 ≤ m/M + 2*H := by linarith [(one_le_div hp).mpr hm]
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hw hg) mp.le)
      (le_mul_of_one_le_right (by positivity) ha)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h.trans ht]

theorem cost (hb : 1 ≤ B) (ht : 64 ≤ t) (hm : (B+1)^t ≤ R.card) (hm' : 10 ≤ R.card)
    (ha : 1 ≤ A) (hL : L ≤ t) (ls : 256*(L:ℝ)^2 ≤ t)
    (tail : ∀ j < t, L ≤ j →
      Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A ≤
        penalty t * (τ t * floorMass B F t R j / 2)^2)
    (hs : (∑ i ∈ range t, ((i:ℝ)+1) * (E B F t R i / (floorMass B F t R i)^2)) ≤ 1/64) :
    limit (floorMass B F t R) (E B F t R) L t (penalty t) < 7/8 := by
  let μ := floorMass B F t R
  let v := E B F t R
  let f := fun i : ℕ => ((i:ℝ)+1) * (v i / (μ i)^2)
  have hv (i : ℕ) : 0 ≤ v i := mul_nonneg (width_pos hb F t i).le (by positivity)
  have hf (i : ℕ) : 0 ≤ f i := by
    have := hv i
    unfold f
    positivity
  have hq : 0 ≤ penalty t := by unfold penalty; positivity
  have hsl := slack (show 4 ≤ t by omega)
  have hp (i : ℕ) : 0 < μ i := pos hb F t i hm'
  have h₁ (i : ℕ) (hi : i ∈ range t) :
      v i / (scale L t i * μ i)^2 + (t:ℝ)*penalty t/τ t ≤
        4*f i + (8064*penalty t + (t:ℝ)*penalty t/τ t) := by
    unfold scale
    split
    · have he : v i / ((1/2:ℝ)*μ i)^2 = 4 * (v i/(μ i)^2) := by
        rw [mul_pow,div_mul_eq_div_div]; ring
      rw [he]
      have hx : 0 ≤ v i/(μ i)^2 := div_nonneg (hv i) (sq_nonneg _)
      unfold f
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hx]
    next hn =>
      have hh : v i / (τ t * μ i)^2 ≤ 8064*penalty t :=
        high (width_pos hb F t i).le (by exact_mod_cast hm) (by positivity)
          (by positivity) ha (tail i (mem_range.mp hi) (le_of_not_gt hn))
          (mul_pos hsl.1 (hp i))
      linarith [hf i]
  have h₂ (j : ℕ) (_hj : j ∈ range L) :
      (∑ i ∈ range j, 16*(farRate t + v i/(μ i*μ j))) ≤
        16*f j + 16*(L:ℝ)*farRate t := by
    refine (sum_le_sum (g := fun _ => 16*(farRate t + v j/(μ j)^2))
      (fun i hi => mul_le_mul_of_nonneg_left (add_le_add_right
        (ratio hb hm' (mem_range.mp hi)) _) (by norm_num))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    have h : (j:ℝ) ≤ L := by exact_mod_cast (mem_range.mp _hj).le
    unfold f
    linarith [mul_le_mul_of_nonneg_right h hsl.2.2.1.le,div_nonneg (hv j) (sq_nonneg (μ j))]
  refine lt_of_le_of_lt (add_le_add (sum_le_sum h₁) (sum_le_sum h₂)) ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h₃ : ∑ i ∈ range t, f i ≤ 1/64 := hs
  have h₄ := (sum_le_sum_of_subset_of_nonneg (range_mono hL) (fun i _ _ => hf i)).trans h₃
  have ht' : (64:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have h₅ : (L:ℝ)*(16*L*farRate t) ≤ 1/8 := by
    have hh : (t:ℝ) * farRate t ≤ 2 := by
      nlinarith only [hsl.2.2.2,hsl.1,mul_le_mul_of_nonneg_right
        (show (2:ℝ) ≤ t by linarith) hsl.2.2.1.le]
    linarith only [hh,mul_le_mul_of_nonneg_right ls hsl.2.2.1.le]
  have h₆ : (t:ℝ)*(8064*penalty t + (t:ℝ)*penalty t/τ t) ≤ 1/4 := by
    unfold penalty τ
    field_simp
    have h7 : (64:ℝ)^2 ≤ (t:ℝ)^2 := pow_le_pow_left₀ (by norm_num) ht' 2
    have h8 : (64:ℝ)^5 ≤ (t:ℝ)^5 := pow_le_pow_left₀ (by norm_num) ht' 5
    nlinarith only [h7,h8,mul_le_mul_of_nonneg_right h7 (show (0:ℝ) ≤ (t:ℝ)^5 by positivity)]
  linarith only [h₃,h₄,h₅,h₆]

#print axioms ratio
#print axioms cost
end
end GN53.Full.Sieve
