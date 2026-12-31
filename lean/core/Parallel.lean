import Criterion
namespace GN53.Full.Parallel
noncomputable section
open Finset MeasureTheory Project
open scoped Classical

def num (a c : ℤ) := a.toNat / Nat.gcd a.toNat c.toNat

lemma reduce_ratio {a c : ℤ} (ha : 0 < a) (hc : 0 < c) :
    0 < num a c ∧ num a c ≤ a.toNat ∧
    Nat.Coprime (num a c) (num c a) ∧
    (num a c : ℤ)*c = (num c a : ℤ)*a := by
  have h : 0 < a.toNat := by omega
  have d := Nat.gcd_pos_of_pos_left c.toNat h
  have e : num a c * Nat.gcd a.toNat c.toNat = a.toNat :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have f : num c a * Nat.gcd a.toNat c.toNat = c.toNat := by
    unfold num
    rw [Nat.gcd_comm c.toNat]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at e; omega),
    Nat.div_le_self _ _,?_,?_⟩
  · unfold num
    rw [Nat.gcd_comm c.toNat]
    exact Nat.coprime_div_gcd_div_gcd d
  have eq : num a c * c.toNat = num c a * a.toNat := by
    calc
      _ = num a c * (num c a * Nat.gcd a.toNat c.toNat) := congrArg _ f.symm
      _ = num c a * (num a c * Nat.gcd a.toNat c.toNat) := by ring
      _ = _ := congrArg _ e
  have e' := congrArg (fun n : ℕ => (n : ℤ)) eq
  simpa only [Nat.cast_mul, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hc.le] using e'

lemma divides {a b c d : ℤ} (ha : 0 < a) (hc : 0 < c) (h : a*d-b*c = 0) :
    (num a c : ℤ) ∣ a ∧ (num a c : ℤ) ∣ b := by
  obtain ⟨_,_,co,e⟩ := reduce_ratio ha hc
  have e' : (num a c : ℤ)*d = (num c a : ℤ)*b := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination (num a c : ℤ)*h + b*e
  have k : IsCoprime (num a c : ℤ) (num c a : ℤ) := by
    exact_mod_cast co
  exact ⟨k.dvd_of_dvd_mul_left ⟨c,e.symm⟩, k.dvd_of_dvd_mul_left ⟨d,e'.symm⟩⟩

#print axioms divides
end
end GN53.Full.Parallel
