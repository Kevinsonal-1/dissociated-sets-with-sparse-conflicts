import Mathlib
namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1400000

lemma sum_bound {d B : ℕ} {c : ℕ → ℤ} {p u : ℕ → ℝ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ)) (hp : ∀ i < d, |p i| ≤ u i) :
    |∑ i ∈ range d, (c i:ℝ)*p i| ≤ B * ∑ i ∈ range d, u i := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul (by exact_mod_cast hc i (mem_range.mp hi)) (hp i (mem_range.mp hi))
    (abs_nonneg _) (by positivity)

lemma dominant {d B : ℕ} {c : ℕ → ℤ} {p u : ℕ → ℝ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ)) (hp : ∀ i < d, |p i| ≤ u i)
    (hd : ∀ i < d, B*(∑ j ∈ range i, u j) < p i)
    (hz : ∑ i ∈ range d, (c i:ℝ)*p i = 0) :
    ∀ i < d, c i = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ] at hz
    have hc' := fun i (hi : i < d) => hc i (by omega)
    have hp' := fun i (hi : i < d) => hp i (by omega)
    have hlast : c d = 0 := by
      by_contra h
      have ha : (1:ℝ) ≤ |(c d:ℝ)| := by
        exact_mod_cast (show (1:ℤ) ≤ |c d| by have := abs_pos.mpr h; omega)
      have hi := (sum_bound hc' hp').trans_lt (hd d (by omega))
      rw [eq_neg_of_add_eq_zero_left hz,abs_neg,abs_mul] at hi
      nlinarith [abs_nonneg (p d),le_abs_self (p d)]
    rw [hlast,Int.cast_zero,zero_mul,add_zero] at hz
    intro i hi
    by_cases e : i = d
    · rwa [e]
    exact ih hc' hp' (fun j hj => hd j (by omega)) hz i (by omega)

def dot (d : ℕ) (c w : ℕ → ℤ) : ℤ := ∑ i ∈ range d, c i * w i

lemma round_near {d B : ℕ} {c a : ℕ → ℤ} {x ρ : ℕ → ℝ} {u s : ℝ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ))
    (hu : |u| ≤ 1/4)
    (hr : B * (∑ i ∈ range d, ρ i) < (1:ℝ)/4)
    (ha : ∀ i < d, |(a i:ℝ) - u*x i| ≤ ρ i)
    (hs : |s+∑ i ∈ range d, (c i:ℝ)*x i| < 1) :
    |(dot d c a:ℝ)+u*s| < 1/2 := by
  have h1 := (sum_bound hc (p:=fun i => (a i:ℝ) - u*x i) ha).trans_lt hr
  have h2 : |u*(s+∑ i ∈ range d,(c i:ℝ)*x i)| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul hu hs.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he : (dot d c a:ℝ)+u*s =
      (∑ i ∈ range d, (c i:ℝ)*((a i:ℝ)-u*x i)) + u*(s+∑ i ∈ range d,(c i:ℝ)*x i) := by
    unfold dot
    push_cast
    simp only [mul_add, mul_sub, sum_sub_distrib, mul_sum]
    simp_rw [show ∀ i, (c i:ℝ)*(u*x i) = u*((c i:ℝ)*x i) from fun _ => by ring,← mul_sum]
    ring
  rw [he]
  exact (abs_add_le _ _).trans_lt (by linarith only [h1,h2])

#print axioms dominant
#print axioms round_near
end
end GN53.Full
