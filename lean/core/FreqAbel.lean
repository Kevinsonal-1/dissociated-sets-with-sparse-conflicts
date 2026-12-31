import Mathlib
namespace GN53.Full.Freq
noncomputable section
open Finset
open Real
def mass (i : ℕ) := if i.Prime then log (i:ℝ) else 0

lemma prime_prefix (k : ℕ) : ∑ i ∈ range k, mass i ≤ ∑ _i ∈ range k, (2:ℝ) := by
  have h : (∑ i ∈ range k, mass i) ≤ Chebyshev.theta k := by
    unfold mass
    rw [← sum_filter,Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast]
    refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ ?_) ?_
    · intro i hi
      exact mem_Icc.mpr ⟨Nat.zero_le _,(mem_range.mp hi).le⟩
    · intro i hi _
      exact log_nonneg (by exact_mod_cast (mem_filter.mp hi).2.one_lt.le)
  refine (h.trans (Chebyshev.theta_le_log4_mul_x (by positivity))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (k:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (4:ℝ) = 2 * 2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9]

lemma abel {s : Finset ℕ} {r n : ℕ} {w F : ℕ → ℝ}
    (hr : r ≤ n) (hs : ∀ p ∈ s, p.Prime ∧ r ≤ p ∧ p ≤ n)
    (hw : ∀ i, r ≤ i → 0 ≤ w i)
    (ha : ∀ i j, r ≤ i → i ≤ j → w j ≤ w i)
    (hf : ∀ i, r ≤ i → w (i+1) ≤ F (i+1) - F i) :
    ∑ p ∈ s, log p * w p ≤ 2 * (((r:ℝ)+1)*w r + (F n - F r)) := by
  let g := fun i => w (max r i)
  have h0 : 0 ≤ g := fun _ => hw _ (le_max_left ..)
  have hm : Antitone g := fun i j hij => ha _ _ (le_max_left ..) (max_le_max_left _ hij)
  have h := sum_mul_le_sum_mul_of_sum_range_le (n := n+1) (fun i _ => prime_prefix i) h0
    (hm.antitoneOn (s := Set.Iio (n+1)))
  have sub : s ⊆ range (n+1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (hs p hp).2.2)
  have eq : ∑ p ∈ s, log p * w p = ∑ p ∈ s, mass p * g p := by
    exact sum_congr rfl fun p hp => by simp [mass,g,(hs p hp).1,max_eq_right (hs p hp).2.1]
  rw [eq]
  have hh : ∑ i ∈ range (n+1), g i ≤ ((r:ℝ)+1)*w r + (F n - F r) := by
    clear h hs sub eq
    induction n,hr using Nat.le_induction with
    | base =>
      have he : ∑ i ∈ range (r+1), g i = ∑ _i ∈ range (r+1), w r :=
        sum_congr rfl fun i hi => by simp [g,max_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
      simp [he]
    | succ k hk ih =>
      rw [sum_range_succ,show g (k+1) = w (k+1) from congrArg w (max_eq_right (by omega))]
      linarith [hf k hk]
  refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) (h.trans ?_)
  · intro i _ _
    apply mul_nonneg _ (h0 i)
    unfold mass
    split
    · rename_i hi
      exact log_nonneg (by exact_mod_cast hi.one_lt.le)
    · exact le_rfl
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)

#print axioms abel
lemma log_step {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    (y-x)/y ≤ log y - log x := by
  have hy := hx.trans_le h
  rw [← log_div hy.ne' hx.ne', sub_div, div_self hy.ne']
  simpa only [inv_div] using one_sub_inv_le_log_of_pos (div_pos hy hx)

lemma delta {i : ℕ} (hi : 2 ≤ i) :
    1/((i:ℝ)+1) ≤ log ((i:ℝ)+1) - log (i:ℝ) := by
  simpa using log_step (show 0 < (i:ℝ) by positivity) (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))

lemma log_pos_nat {i : ℕ} (hi : 2 ≤ i) : 0 < log (i:ℝ) := log_pos (by exact_mod_cast hi)

lemma sum_log_div {s : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ n) :
    ∑ p ∈ s, log p * (1/(p:ℝ)) ≤ 3 + 2*log n := by
  have h := abel (s := s) (w := fun p => 1/(p:ℝ)) (F := fun p => log p) hn
    (fun p hp => ⟨(hs p hp).1,(hs p hp).1.two_le,(hs p hp).2⟩)
    (fun i _ => by positivity) (fun i j hi hij => one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast hij)) (fun i hi => by simpa using delta hi)
  push_cast at h
  linarith [log_two_gt_d9]

lemma sum_log_sqrt {s : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ n) :
    ∑ p ∈ s, log p * (1/√(p:ℝ)) ≤ 6 + 4*√(n:ℝ) := by
  have h := abel (s := s) (w := fun p => 1/√(p:ℝ)) (F := fun p => 2*√(p:ℝ)) hn
    (fun p hp => ⟨(hs p hp).1,(hs p hp).1.two_le,(hs p hp).2⟩)
    (fun i _ => by positivity) (fun i j hi hij => one_div_le_one_div_of_le (by positivity)
      (sqrt_le_sqrt (by exact_mod_cast hij))) (by
        intro i hi
        push_cast
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) i),sq_sqrt
          (show 0 ≤ (i:ℝ)+1 by positivity),sq_nonneg (√((i:ℝ)+1)-√(i:ℝ))])
  push_cast at h
  have ht : 1 / √(2:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg (2:ℝ)]
  linarith [sqrt_nonneg (2:ℝ)]

lemma sum_recip {s : Finset ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ n) :
    ∑ p ∈ s, 1/(p:ℝ) ≤ 2 * (3*(1/(2*log 2)) + (log (log n) - log (log 2))) := by
  have h := abel (s := s) (w := fun p => 1/((p:ℝ)*log p)) (F := fun p => log (log p)) hn
    (fun p hp => ⟨(hs p hp).1,(hs p hp).1.two_le,(hs p hp).2⟩)
    (fun i hi => by have := log_pos_nat hi; positivity) (by
      intro i j hi hij
      have := log_pos_nat hi
      exact one_div_le_one_div_of_le (by positivity) (mul_le_mul (by exact_mod_cast hij)
        (log_le_log (by positivity) (by exact_mod_cast hij)) this.le (by positivity))) (by
      intro i hi
      push_cast
      have h1 := log_pos_nat hi
      have h2 := log_le_log (show 0 < (i:ℝ) by positivity)
        (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num))
      rw [← div_div]
      exact (div_le_div_of_nonneg_right (delta hi) (h1.trans_le h2).le).trans (log_step h1 h2))
  norm_num only [Nat.cast_ofNat,show (2:ℝ)+1 = 3 by norm_num] at h
  refine le_trans (sum_le_sum fun p hp => ?_) h
  have hi := log_pos_nat (hs p hp).1.two_le
  have hh := (hs p hp).1.pos
  exact le_of_eq (by field_simp)

#print axioms sum_log_div
#print axioms sum_log_sqrt
#print axioms sum_recip

end
end GN53.Full.Freq
