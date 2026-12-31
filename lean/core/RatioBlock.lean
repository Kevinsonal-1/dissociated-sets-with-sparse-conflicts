import Units
open Finset
namespace GN53.Full.Ratio
noncomputable section
set_option maxHeartbeats 3000000

theorem invalid {B : ℕ} (hB : 3 ≤ B) {x y : ℝ} (ne : x ≠ y)
    (rel : 3*x = 2*y) : ¬ Sep B {x,y} := by
  intro h
  let c := fun z : ℝ => if z=x then (3:ℤ) else -2
  have b : ∀ z ∈ ({x,y} : Finset ℝ), |c z| ≤ (B:ℤ) := by
    intro z _
    unfold c
    split <;> norm_num <;> omega
  have w := h c b ⟨x,by simp,by simp [c]⟩
  rw [sum_insert (by simp [ne]),sum_singleton] at w
  norm_num [c,ne.symm] at w
  rw [show 3*x + -(2*y) = 0 by linarith] at w
  norm_num at w

abbrev Idx (r t : ℕ) := Fin r × Fin (t+1) × Bool
variable {r t : ℕ}
def size (r t : ℕ) : ℕ := r*(t+1)
def num (i : Idx r t) := i.1.val*(t+1)+i.2.1.val
def val (i : Idx r t) : ℕ := (if i.2.2 then 3 else 2)*(4*size r t+num i)
def pt (i : Idx r t) : ℝ := val i
def mate (i : Idx r t) : Idx r t := (i.1,i.2.1,!i.2.2)

lemma num_lt (i : Idx r t) : num i < size r t := by
  have hl := Nat.mul_le_mul_right (t+1) (show i.1.val+1 ≤ r from i.1.isLt)
  rw [Nat.succ_mul] at hl
  unfold num size
  have ht := i.2.1.isLt
  omega

lemma num_inj {i j : Idx r t} (h : num i = num j) : i.1=j.1 ∧ i.2.1=j.2.1 := by
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold num at h
  have e : i.1.val = j.1.val := by
    rcases lt_trichotomy i.1.val j.1.val with lt|eq|gt
    · have hl := Nat.mul_le_mul_right (t+1) (show i.1.val+1 ≤ j.1.val from lt)
      rw [Nat.succ_mul] at hl
      omega
    · exact eq
    · have hl := Nat.mul_le_mul_right (t+1) (show j.1.val+1 ≤ i.1.val from gt)
      rw [Nat.succ_mul] at hl
      omega
  rw [e] at h
  exact ⟨Fin.ext e,Fin.ext (by omega)⟩

lemma pt_inj : Function.Injective (pt (r:=r) (t:=t)) := by
  intro i j h
  unfold pt at h
  have e : val i = val j := by exact_mod_cast h
  have hi := num_lt i
  have hj := num_lt j
  have ee : num i = num j ∧ i.2.2 = j.2.2 := by
    unfold val at e
    cases hh : i.2.2 <;> cases hg : j.2.2 <;> simp [hh,hg] at e ⊢ <;> omega
  obtain ⟨f,g⟩ := num_inj ee.1
  exact Prod.ext f (Prod.ext g ee.2)

lemma pt_band (i : Idx r t) :
    8*(size r t:ℝ) ≤ pt i ∧ pt i ≤ 2*(8*(size r t:ℝ)) := by
  have hi := num_lt i
  unfold pt
  exact_mod_cast (show 8*size r t ≤ val i ∧ val i ≤ 2*(8*size r t) by
    unfold val
    split <;> omega)

lemma pt_gap (i j : Idx r t) (hne : pt i ≠ pt j) : 1 ≤ |pt i-pt j| := by
  have ne : val i ≠ val j := fun e => hne (congrArg Nat.cast e)
  unfold pt
  rcases lt_or_gt_of_ne ne with h|h
  · have hle : (val i:ℝ)+1 ≤ val j := by exact_mod_cast h
    linarith [neg_le_abs ((val i:ℝ)-val j)]
  · have hle : (val j:ℝ)+1 ≤ val i := by exact_mod_cast h
    linarith [le_abs_self ((val i:ℝ)-val j)]

lemma mate_ne (i : Idx r t) : mate i ≠ i := by
  intro h
  have e := congrArg (fun z : Idx r t => z.2.2) h
  change (!i.2.2) = i.2.2 at e
  cases he : i.2.2 <;> simp [he] at e

lemma bad_mate {B : ℕ} (hb : 3 ≤ B) (i : Idx r t) : ¬ Sep B {pt i,pt (mate i)} := by
  have ne := pt_inj.ne (mate_ne i)
  cases he : i.2.2
  · apply invalid hb ne.symm
    simp [pt,val,mate,num,he]
    ring
  · rw [pair_comm]
    apply invalid hb ne
    simp [pt,val,mate,num,he]
    ring
#print axioms bad_mate
end
end GN53.Full.Ratio
