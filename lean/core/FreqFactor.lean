import FreqIter
import FreqLocal
namespace GN53.Full.Freq
noncomputable section
open Finset

def Sufficient (M : ℕ) (ε : ℝ) (p : ℕ) (L : ℝ) : Prop :=
  1 + 16*rate p ≤ L ∨
    ∃ b : ℝ, 0 < b ∧ 64*rate p ≤ ε*Real.sqrt b ∧ 1 ≤ L ∧
      (b < 1/(M:ℝ) ∨ ∃ A : ℝ, 0 < A ∧ b^ε ≤ 1 - A/4 ∧ 1 + 256*(rate p)^2/A ≤ L)

lemma off_symm (p i j : ℕ) : off p i j = off p j i := by
  simp [off,primeK,Nat.dist_comm i j,eq_comm]

lemma off_nn (p i j : ℕ) : 0 ≤ off p i j := by
  unfold off primeK; split <;> positivity

lemma factor {M p : ℕ} {ε L : ℝ} (hp : p.Prime) (hM : 0 < M)
    (he : 0 < ε) (hh : (1/2:ℝ)^ε ≤ 1-ε/4) (hc : Sufficient M ε p L) :
    Factor M ε p L := by
  intro I y hy hsum
  have hn : I.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hsum
  obtain ⟨h,hI,hh'⟩ := exists_max_image I y hn
  let x := fun i => Real.sqrt (y i ^ (1+ε))
  have hyp (i) (hi : i ∈ I) : 0 ≤ y i := le_trans (by positivity) (hy i hi)
  have hx (i) (hi : i ∈ I) : (x i)^2 = y i ^ (1+ε) :=
    Real.sq_sqrt (Real.rpow_nonneg (hyp i hi) _)
  have hle (i) (hi : i ∈ I) : (x i)^2 ≤ y i := by
    have hi' := hyp i hi
    rw [hx i hi,Real.rpow_add_of_nonneg hi' (by norm_num) he.le,Real.rpow_one]
    exact mul_le_of_le_one_right hi' (Real.rpow_le_one hi' ((single_le_sum hyp hi).trans_eq hsum) he.le)
  let r := ∑ i ∈ I.erase h, y i
  have ht : ∑ i ∈ I, (x i)^2 ≤ 1 := (sum_le_sum hle).trans_eq hsum
  have hm : ∑ i ∈ I.erase h, (x i)^2 ≤ r :=
    sum_le_sum fun i hi => hle i (mem_erase.mp hi).2
  have e : r + y h = 1 := (sum_erase_add I y hI).trans hsum
  have hy' (i) (hi : i ∈ I.erase h) : y i ≤ r :=
    single_le_sum (fun j hj => hyp j (mem_erase.mp hj).2) hi
  have hhalf : ∀ i ∈ I.erase h, y i ≤ 1/2 :=
    fun i hi => by linarith [hy' i hi,hh' i (mem_erase.mp hi).2]
  have gap := diagonal_gap hI hyp hsum he.le hx hhalf hh
  have d : ∀ i j, primeK p i j * (x i * x j) =
      (if i = j then (x i)^2 else 0) + off p i j * (x i * x j) := by
    intro i j
    by_cases hij : i = j
    · simp [hij,primeK,off,sq]
    · simp [hij,off]
  change (∑ i ∈ I, ∑ j ∈ I, primeK p i j * (x i * x j)) ≤ L
  have diag : (∑ i ∈ I, if i ∈ I then (x i)^2 else 0) = ∑ i ∈ I, (x i)^2 :=
    sum_congr rfl fun _ hi => ite_eq_left hi
  simp only [d,sum_add_distrib,sum_ite_eq,diag]
  have hw := (rate_bounds hp).1
  have hbd := off_diag h (fun i _ j _ => off_nn p i j) (off_symm p) (by simp [off])
    (by positivity : 0 ≤ 8*rate p) (fun i _ => row hp I i) ht hm
  rcases hc with hc|⟨b,hb,hscale,hL,hc⟩
  · have hh1 := hbd 1
    have hr1 : r ≤ 1 := by linarith [hyp h hI]
    linarith only [ht,hc,hh1,mul_le_mul_of_nonneg_left hr1 hw.le]
  by_cases hr : b ≤ r
  · have hrp := hb.trans_le hr
    have hh2 := hbd (Real.sqrt r)
    rw [Real.sq_sqrt hrp.le] at hh2
    have hu := hscale.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) he.le)
    refine le_trans ?_ hL
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hrp)
    linarith only [hh2,mul_le_mul_of_nonneg_right hu hrp.le,
      mul_le_mul_of_nonneg_left gap (Real.sqrt_nonneg r)]
  rcases hc with hc|⟨A,hA,ha,hc⟩
  · have hzero : ∀ i ∈ I, i = h := by
      intro i hi
      by_contra ne
      exact hr (hc.le.trans ((hy i hi).trans (hy' i (mem_erase.mpr ⟨ne,hi⟩))))
    have h0 : I = {h} := by
      ext i
      rw [mem_singleton]
      exact ⟨hzero i, fun e => e.symm ▸ hI⟩
    have hh0 : (∑ i ∈ I, ∑ j ∈ I, off p i j * (x i * x j)) = 0 := by simp [h0,off]
    rw [hh0,add_zero]
    exact ht.trans hL
  · have hgap := diagonal_gap hI hyp hsum he.le hx
      (fun i hi => (hy' i hi).trans (le_of_not_ge hr)) ha
    have hh3 := local_factor (ε := ε) h (fun i _ j _ => off_nn p i j) (off_symm p)
      (by simp [off]) (by positivity : 0 < 8*rate p) (fun i _ => row hp I i)
      ht hm hA (Or.inr hgap)
    rw [show 4 * (8 * rate p)^2 = 256*(rate p)^2 by ring] at hh3
    exact hh3.trans hc
#print axioms factor

end
end GN53.Full.Freq
