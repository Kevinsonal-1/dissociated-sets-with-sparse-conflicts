import Mathlib
namespace GN53.Full
set_option maxHeartbeats 1200000
def Room (d D m : ℕ) := d^2 * ((d-1)*D) + D ≤ d^2*m

lemma narrow {d D m : ℕ} (hd : 2 ≤ d) (hn : ¬ Room d D m) :
    m < d*D := by
  by_contra! hh
  apply hn
  unfold Room
  have hid : (d-1)*D + D = d*D := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h1 : 1 ≤ d^2 := by nlinarith
  calc
    _ ≤ d^2 * ((d-1)*D) + d^2 * D := Nat.add_le_add_left (Nat.le_mul_of_pos_left D h1) _
    _ = d^2 * (d*D) := by rw [← mul_add,hid]
    _ ≤ _ := Nat.mul_le_mul_left _ hh

lemma enough {d D m g k h : ℕ} (hd : 2 ≤ d) (ht : 2*h*k ≤ d)
    (hn : ¬ Room d D m) (hg : d*(D+1) ≤ m + g) :
    d*(d*D+h*(k*D)) + h*(d*(k*D)) < 4*d^2*g := by
  unfold Room at hn
  have he : d-1+1=d := by omega
  have hb : d^2*D < d^2*g + D := by
    have hi : d^2*(d*D) = d^2*((d-1)*D) + d^2*D := by
      rw [← mul_add,← Nat.succ_mul, Nat.succ_eq_add_one,he]
    have hm : d*D ≤ m+g := by nlinarith only [hg]
    nlinarith only [hi, Nat.mul_le_mul_left (d^2) hm,hn]
  have hd' : 2*D ≤ d^2*D := Nat.mul_le_mul_right D (by nlinarith)
  nlinarith only [Nat.mul_le_mul_right (d*D) ht, hb, hd']

lemma residual {d D m g e m' C : ℕ}
    (low : d^2*((d-1)*D) ≤ d^2*m + C*D)
    (gain : 4*(C+5)*D ≤ 4*d^2*g) (cost : d^2*e ≤ D)
    (half : 2*e+2 ≤ d) (eq : m' + e*(D+1) = m+g) :
    Room (d-e) D m' := by
  have he : d-e-1+e = d-1 := by omega
  have hd : d^2*((d-1)*D) = d^2*((d-e-1)*D) + d^2*(e*D) := by
    rw [← mul_add,← add_mul,he]
  have hx : d^2*((d-e-1)*D) + 4*D ≤ d^2*m' := by
    nlinarith only [low, gain, cost, hd, congrArg (fun x : ℕ => d^2*x) eq]
  have hh : d ≤ 2*(d-e) := by omega
  have ht : d^2 ≤ 4*(d-e)^2 := by nlinarith [Nat.pow_le_pow_left hh 2]
  apply le_of_mul_le_mul_left _ (show 0 < d^2 from pow_pos (by omega) _)
  nlinarith only [Nat.mul_le_mul_left ((d-e)^2) hx,Nat.mul_le_mul_right D ht]

lemma exp4 (d : ℕ) (hd : 16 ≤ d) : d^4 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    have hx : 16*(d+1) ≤ 17*d := by omega
    nlinarith only [Nat.pow_le_pow_left hx 4, ih, Nat.zero_le (d^4)]

lemma expenses {d m D e m' g : ℕ} (hd : 16 ≤ d)
    (hw : d^4 ≤ m) (he : 4*e ≤ d)
    (hn : ¬ Room d D m) (low : (d-2)*D ≤ m)
    (eq : m' + e*(D+1) = m+g) :
    d^2*e ≤ D ∧ m ≤ 2*m' := by
  have hh := narrow (by omega) hn
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < d by omega)
    nlinarith only [hw,hh,Nat.mul_le_mul_left (d^3) (show e ≤ d by omega)]
  · have hf : 2*e + 1 ≤ d-2 := by omega
    have hcost : 2*e ≤ D := by
      apply le_of_mul_le_mul_left _ (show 0 < d by omega)
      nlinarith only [hw,hh,Nat.mul_le_mul_left d (show 2*e ≤ d by omega),
        Nat.pow_le_pow_right (show 0 < d by omega) (show 2 ≤ 4 by decide)]
    nlinarith only [low,Nat.mul_le_mul_right D hf, hcost,eq,Nat.zero_le g]

#print axioms residual
end GN53.Full
