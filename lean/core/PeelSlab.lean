import Peel
namespace GN53.Full.Peel
open Finset Real
noncomputable section

lemma log_sum (n : ℕ) (hn : 0 < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ s, log p / (p:ℝ) ≤ 2 * log n := by
  let m := n.factorial
  have hm : 0 < m := Nat.factorial_pos _
  have sub : s ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hs p hp).1, Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2, hm.ne'⟩
  have eq : log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * log p := by
    have e : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ) ^ m.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
    have nz : ∀ p ∈ m.primeFactors, (p:ℝ) ^ m.factorization p ≠ 0 := by
      intro p hp
      have := (Nat.mem_primeFactors.mp hp).1.pos
      positivity
    rw [e,Real.log_prod nz]
    simp only [Real.log_pow]
  have hlog : log m ≤ (n:ℝ) * log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have aux : ∑ p ∈ s, (m.factorization p : ℝ) * log p ≤ (n:ℝ) * log n := by
    rw [eq] at hlog
    exact (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
      mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)))).trans hlog
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  rw [mul_left_comm (n:ℝ) 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left aux (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpr,hpn⟩ := hs p hp
  have dp := hpr.pos
  have he : n / p ≤ m.factorization p := by
    dsimp [m]
    rw [Nat.factorization_factorial hpr (show Nat.log p n < Nat.log p n + 2 by omega)]
    have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (single_le_sum (f := fun i => n / p^i) (fun i _ => Nat.zero_le _) h1)
  have hh : n ≤ 2 * m.factorization p * p := by
    have h1 := Nat.div_pos hpn dp
    have h2 := Nat.mod_lt n dp
    have h3 := Nat.mod_add_div n p
    have h4 := Nat.mul_le_mul_right p (show n/p + 1 ≤ 2 * m.factorization p by omega)
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n / p) p] at h4
    omega
  have hd : (n:ℝ)/p ≤ 2 * (m.factorization p:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hh)
  rw [← mul_assoc 2, show (n:ℝ)*(log p / p) = (n:ℝ)/p * log p by ring]
  exact mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by exact_mod_cast dp))

lemma slab {X : ℝ} (hX : 1 < X) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ X < p ∧ (p:ℝ) ≤ X^2) :
    ∑ p ∈ s, 1 / (p:ℝ) ≤ 4 := by
  let n := ⌊X^2⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (by nlinarith)
  have hlog := log_sum n hn s (fun p hp => ⟨(hs p hp).1,Nat.le_floor (hs p hp).2.2⟩)
  have hl := Real.log_le_log (show 0 < (n:ℝ) by positivity) (Nat.floor_le (sq_nonneg X))
  rw [Real.log_pow] at hl
  apply le_of_mul_le_mul_left _ (Real.log_pos hX)
  rw [mul_sum]
  refine le_trans (sum_le_sum fun p hp => ?_) (hlog.trans (by push_cast at hl; linarith))
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (hs p hp).2.1.le) (by positivity)

#print axioms slab
end
end GN53.Full.Peel
