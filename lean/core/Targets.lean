import Frame
namespace GN53.Full
noncomputable section
open Finset
set_option maxHeartbeats 1200000

def radius (B i : ℕ) : ℝ := 1 / (4 * B * (i+1:ℝ)*(i+2))
lemma radius_sum {B : ℕ} (hb : 1 ≤ B) (t : ℕ) :
    B * (∑ i ∈ range t, radius B i) < (1:ℝ)/4 := by
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have e : (B:ℝ) * (∑ i ∈ range t, radius B i) = 1/4 - 1/(4*((t:ℝ)+1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
      unfold radius
      rw [show (t:ℝ)+1+1 = t+2 by ring]
      field_simp
      ring
  rw [e]
  exact sub_lt_self _ (by positivity)

def width (B t : ℕ) (η : ℝ) (i : ℕ) : ℝ :=
  η * (Real.sqrt (B+1))^i / (4*B*((B:ℝ)+1)^t)

def acc (B t : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => ((B:ℝ)+1)*acc B t η i + width B t η i

def target (B t : ℕ) (η : ℝ) (i : ℕ) : ℝ :=
    B * acc B t η i + width B t η i

lemma target_sum (B t : ℕ) (η : ℝ) (i : ℕ) :
    ∑ j ∈ range i, target B t η j = acc B t η i := by
  induction i with
  | zero => simp [acc]
  | succ i ih =>
    rw [sum_range_succ,ih,acc]
    unfold target
    ring

lemma target_step (B t : ℕ) (η : ℝ) (i : ℕ) :
    target B t η i = B * (∑ j ∈ range i, target B t η j) + width B t η i := by
  rw [target_sum]
  rfl

lemma target_total {B : ℕ} (hb : 1 ≤ B) (t : ℕ) {η : ℝ} (hη : 0 < η) :
    B * (∑ i ∈ range t, target B t η i) < η := by
  let b := (B:ℝ)+1
  let a := Real.sqrt b
  have hb' : 2 ≤ b := by unfold b;have h : (1:ℝ) ≤ B := by exact_mod_cast hb
                         linarith
  have hb0 : 0 < b := by linarith
  have hB : 0 < (B:ℝ) := by exact_mod_cast hb
  have ha : 0 < a := Real.sqrt_pos.mpr hb0
  have ha2 : a^2 = b := Real.sq_sqrt hb0.le
  have hab : 1 ≤ 2*(b-a) := by nlinarith [sq_nonneg (a-3/2)]
  have aux (j : ℕ) : 4*b^t * (B * (∑ i ∈ range j, target B t η i)) ≤
      2*η*(b^j-a^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,target_step B t η j,pow_succ b j,pow_succ a j]
      have hw : 4*b^t*(B*width B t η j) = η*a^j := by
        change 4*b^t*(B*(η*a^j / (4*B*b^t))) = _
        field_simp
      have eq : 4*b^t*(B*((∑ i ∈ range j,target B t η i) +
          (B * (∑ i ∈ range j,target B t η i) + width B t η j))) =
          b*(4*b^t*(B*(∑ i ∈ range j,target B t η i))) + η*a^j := by
        rw [← hw,show b = (B:ℝ)+1 from rfl]
        ring
      rw [eq]
      nlinarith only [mul_le_mul_of_nonneg_left ih hb0.le,
        mul_le_mul_of_nonneg_left hab (show 0 ≤ η*a^j by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*b^t by positivity)
  nlinarith only [aux t,show 0 < η*b^t by positivity,show 0 < η*a^t by positivity]

#print axioms target_total
#print axioms radius_sum
end
end GN53.Full
