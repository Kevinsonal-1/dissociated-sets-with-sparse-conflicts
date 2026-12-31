import Project
namespace GN53.Full.Project
noncomputable section
open Finset Pick Pick.Sharp
open scoped Classical
set_option maxHeartbeats 1500000

variable {Ω : Type*} (p : Avg Ω)

lemma restricted {S T : Finset ℝ} (h : S ⊆ T) (f : ℝ → ℝ) :
    ∑ x ∈ S, f x = ∑ x ∈ T, f x * ind (x ∈ S) := by
  have hf : T.filter (fun x => x ∈ S) = S := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => h hx
  simp only [ind,mul_ite,mul_one,mul_zero,← sum_filter,hf]

lemma first {S : Finset ℝ} {U : Ω → Finset ℝ} {a : ℝ}
    (sub : ∀ w, U w ⊆ S)
    (hit : ∀ x ∈ S, p.E (fun w => ind (x ∈ U w)) = a) :
    p.E (fun w => ((U w).card:ℝ)) = S.card*a := by
  have h (w : Ω) : ((U w).card:ℝ) = ∑ x ∈ S, ind (x ∈ U w) := by
    simpa using restricted (sub w) (fun _ => 1)
  simp only [h]
  rw [p.sum S (fun x w => ind (x ∈ U w)),sum_congr rfl hit,sum_const,nsmul_eq_mul]

def pairs (c : ℝ → ℝ → ℝ) (S T : Finset ℝ) := ∑ x ∈ S, ∑ y ∈ T, c x y

lemma pairs_one (S T : Finset ℝ) :
    pairs (fun _ _ => 1) S T = S.card * (T.card:ℝ) := by simp [pairs]

lemma pairs_eq {S T U W : Finset ℝ} (hu : U ⊆ S) (hw : W ⊆ T) (c : ℝ → ℝ → ℝ) :
    pairs c U W = ∑ x ∈ S, ∑ y ∈ T, c x y * (ind (x ∈ U) * ind (y ∈ W)) := by
  unfold pairs
  rw [restricted hu]
  refine sum_congr rfl fun x _ => ?_
  rw [restricted hw,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

variable {S T : Finset ℝ} {U W : Ω → Finset ℝ} {a b : ℝ} {k : ℝ → ℝ → ℝ}

lemma pair_bound (hu : ∀ w, U w ⊆ S) (hw : ∀ w, W w ⊆ T)
    (c : ℝ → ℝ → ℝ) (hc : ∀ x y, 0 ≤ c x y ∧ c x y ≤ 1)
    (hk : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ k x y)
    (corr : ∀ x ∈ S, ∀ y ∈ T,
       p.E (fun w => ind (x ∈ U w) * ind (y ∈ W w)) ≤ a*b + k x y) :
    p.E (fun w => pairs c (U w) (W w)) ≤ a*b * pairs c S T + pairs k S T := by
  have eq (w : Ω) := pairs_eq (hu w) (hw w) c
  simp only [eq]
  rw [p.sum S (fun x w => ∑ y ∈ T, c x y * (ind (x ∈ U w) * ind (y ∈ W w)))]
  unfold pairs
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [p.sum T (fun y w => c x y * (ind (x ∈ U w) * ind (y ∈ W w))),
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [p.mul]
  refine (mul_le_mul_of_nonneg_left (corr x hx y hy) (hc x y).1).trans ?_
  rw [mul_add,mul_comm (c x y) (a*b)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (hk x hx y hy) (hc x y).2)

lemma variance (hu : ∀ w, U w ⊆ S)
    (hit : ∀ x ∈ S, p.E (fun w => ind (x ∈ U w)) = a)
    (hk : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ k x y)
    (corr : ∀ x ∈ S, ∀ y ∈ S,
       p.E (fun w => ind (x ∈ U w) * ind (y ∈ U w)) ≤ a*a + k x y) :
    p.E (fun w => (((U w).card:ℝ)-S.card*a)^2) ≤ pairs k S S := by
  have h := pair_bound p hu hu (fun _ _ => 1) (by intros; norm_num) hk corr
  simp only [pairs_one] at h
  have eq (w : Ω) : (((U w).card:ℝ)-S.card*a)^2 =
      (U w).card * ((U w).card:ℝ) + (-(2*S.card*a)) * (U w).card + (S.card*a)^2 := by ring
  simp only [eq,p.add,p.mul,p.const,first p hu hit]
  linarith

lemma edges {N : ℝ → Finset ℝ} (hu : ∀ w, U w ⊆ S) (hw : ∀ w, W w ⊆ T)
    (hk : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ k x y)
    (corr : ∀ x ∈ S, ∀ y ∈ T,
       p.E (fun w => ind (x ∈ U w) * ind (y ∈ W w)) ≤ a*b + k x y) :
    p.E (fun w => Pick.count (Adj N) (U w) (W w)) ≤
      a*b * Pick.count (Adj N) S T + pairs k S T := by
  exact pair_bound p hu hw (edge (Adj N)) (by
    intro x y; unfold edge; split <;> norm_num) hk corr

#print axioms variance
#print axioms edges

end
end GN53.Full.Project
