import Score
namespace GN53.Full.Project
noncomputable section
open Finset Pick Pick.Sharp
open scoped Classical
set_option maxHeartbeats 1500000

variable {Ω : Type*}

/-- A positive normalized average, e.g. a finite distribution on hit patterns. -/
structure Avg (Ω : Type*) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ {f g : Ω → ℝ}, (∀ w, f w ≤ g w) → E f ≤ E g
  const : ∀ c : ℝ, E (fun _ => c) = c

variable (p : Avg Ω)

lemma Avg.add (f g : Ω → ℝ) :
    p.E (fun w => f w + g w) = p.E f + p.E g := map_add p.E f g

lemma Avg.mul (a : ℝ) (f : Ω → ℝ) :
    p.E (fun w => a * f w) = a * p.E f := map_smul p.E a f

lemma Avg.div (f : Ω → ℝ) (a : ℝ) :
    p.E (fun w => f w / a) = p.E f / a := by
  simp only [div_eq_inv_mul, p.mul]

lemma Avg.sum {α : Type*} (S : Finset α) (f : α → Ω → ℝ) :
    p.E (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, p.E (f i) := by
  rw [← map_sum]
  congr 1
  ext w
  simp

def ind (a : Prop) : ℝ := if a then 1 else 0

lemma ind_nn (a : Prop) : 0 ≤ ind a := by unfold ind; split <;> norm_num

variable {N : ℝ → Finset ℝ} {V : Ω → ℕ → Finset ℝ} {μ : ℕ → ℝ}
    {L t B : ℕ} {R P : Finset ℝ} {bad : ℝ → Ω → Prop}

theorem pools_of_cost
    (ht : 4 ≤ t) (hL : L ≤ t) (hm : ∀ i < t, 0 < μ i)
    (sub : ∀ w, ∀ i < t, V w i ⊆ R)
    (frame : ∀ w, (∀ s ∈ P, ¬ bad s w) → Nonempty (Frame B t P (V w)))
    (cost : p.E (fun w => loss N (V w) μ L t) +
      p.E (fun w => edgeLoss N (V w) μ L) +
      (∑ s ∈ P, p.E (fun w => ind (bad s w))) < 1) :
    Nonempty (Pools B t N R P) := by
  rw [← p.sum P (fun s w => ind (bad s w)), ← p.add, ← p.add] at cost
  by_contra hn
  apply cost.not_ge
  rw [← p.const 1]
  apply p.mono
  intro w
  have ha : 0 ≤ loss N (V w) μ L t :=
    sum_nonneg fun i hi => penalty_pos _ _ _ _ _ (hm i (mem_range.mp hi))
  have hb : 0 ≤ edgeLoss N (V w) μ L := by
    refine sum_nonneg fun j hj => sum_nonneg fun i hi => ?_
    have hj' := (mem_range.mp hj).trans_le hL
    exact div_nonneg (mul_nonneg (by norm_num) (count_nonneg _ _ _))
      (mul_pos (hm i ((mem_range.mp hi).trans hj')) (hm j hj')).le
  have hc : 0 ≤ ∑ s ∈ P, ind (bad s w) := sum_nonneg fun _ _ => ind_nn _
  by_cases h : ∀ s ∈ P, ¬ bad s w
  · obtain ⟨f⟩ := frame w h
    by_cases hl : loss N (V w) μ L t < 1
    · have he : ¬ edgeLoss N (V w) μ L < 1 :=
        fun he => hn (from_score N (V w) μ L t ht hL hm (sub w) f hl he)
      linarith
    · linarith
  push Not at h
  obtain ⟨s,hs,hbad⟩ := h
  have hx := single_le_sum (f := fun s => ind (bad s w)) (fun _ _ => ind_nn _) hs
  rw [show ind (bad s w) = 1 by simp [ind,hbad]] at hx
  linarith

def budget (μ v : ℕ → ℝ) (e : ℕ → ℕ → ℝ) (L t : ℕ) (q : ℝ) :=
  (∑ i ∈ range t, (v i / (scale L t i * μ i)^2 + (t:ℝ)*q/τ t)) +
  ∑ j ∈ range L, ∑ i ∈ range j, 16 * e i j / (μ i * μ j)

variable {v : ℕ → ℝ} {e : ℕ → ℕ → ℝ} {q η : ℝ}

theorem pools_of_moments
    (ht : 4 ≤ t) (hL : L ≤ t) (hm : ∀ i < t, 0 < μ i)
    (sub : ∀ w, ∀ i < t, V w i ⊆ R)
    (frame : ∀ w, (∀ s ∈ P, ¬ bad s w) → Nonempty (Frame B t P (V w)))
    (off : ∀ s ∈ P, p.E (fun w => ind (bad s w)) ≤ 2*η)
    (var : ∀ i < t, p.E (fun w => (((V w i).card:ℝ)-μ i)^2) ≤ v i)
    (drop : ∀ i < t, p.E (fun w => ((V w i).card:ℝ) -
      (viable (farRate t) (Adj N) (V w) μ L t i).card) ≤ t*q*μ i)
    (edges : ∀ j < L, ∀ i < j, p.E (fun w =>
      Pick.count (Adj N) (V w i) (V w j)) ≤ e i j)
    (small : budget μ v e L t q + P.card*(2*η) < 1) :
    Nonempty (Pools B t N R P) := by
  apply pools_of_cost p ht hL hm sub frame
  apply lt_of_le_of_lt _ small
  unfold budget
  refine add_le_add (add_le_add ?_ ?_) ?_
  · unfold loss
    rw [p.sum _ (fun i w => penalty N (V w) μ L t i)]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hp := hm i hi'
    have hτ := (slack ht).1
    unfold penalty
    simp only [div_pow, p.add, p.div]
    refine add_le_add (div_le_div_of_nonneg_right (var i hi') (sq_nonneg _)) ?_
    refine (div_le_div_of_nonneg_right (drop i hi') (mul_pos hτ hp).le).trans ?_
    exact le_of_eq (by field_simp)
  · unfold edgeLoss
    rw [p.sum _ (fun j w => ∑ i ∈ range j,
      16 * Pick.count (Adj N) (V w i) (V w j) / (μ i * μ j))]
    refine sum_le_sum fun j hj => ?_
    rw [p.sum _ (fun i w => 16 * Pick.count (Adj N) (V w i) (V w j) / (μ i * μ j))]
    refine sum_le_sum fun i hi => ?_
    have hj' := (mem_range.mp hj).trans_le hL
    rw [p.div,p.mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (edges j (mem_range.mp hj) i (mem_range.mp hi)) (by norm_num))
      (mul_pos (hm i ((mem_range.mp hi).trans hj')) (hm j hj')).le
  · simpa using (sum_le_sum off)

def overload (N : ℝ → Finset ℝ) (V : Ω → ℕ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (x : ℝ) (j : ℕ) (w : Ω) :=
  farRate t * μ j < ∑ y ∈ V w j, edge (Adj N) x y

variable {A : ℕ → Finset ℝ} {δ : ℕ → ℝ}

lemma drop_bound {i : ℕ}
    (sub : ∀ w, V w i ⊆ A i) (mean : μ i = (A i).card * δ i)
    (hq : 0 ≤ δ i * q)
    (joint : ∀ x ∈ A i, ∀ j < t, L ≤ j → i < j →
      p.E (fun w => ind (x ∈ V w i ∧ overload N V μ t x j w)) ≤ δ i * q) :
    p.E (fun w => ((V w i).card:ℝ) -
      (viable (farRate t) (Adj N) (V w) μ L t i).card) ≤ t*q*μ i := by
  let J := (range t).filter (fun j => L ≤ j ∧ i < j)
  let f := fun x j w => ind (x ∈ V w i ∧ overload N V μ t x j w)
  refine le_trans (b := p.E (fun w => ∑ x ∈ A i, ∑ j ∈ J, f x j w)) ?_ ?_
  · apply p.mono
    intro w
    let U := viable (farRate t) (Adj N) (V w) μ L t i
    have hu : U ⊆ V w i := filter_subset _ _
    have hcard := card_le_card hu
    have heq : ((V w i).card:ℝ) - U.card = ∑ _x ∈ V w i \ U, (1:ℝ) := by
      simp [card_sdiff_of_subset hu, Nat.cast_sub hcard]
    rw [heq]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans (sub w)) (fun _ _ _ => sum_nonneg fun _ _ => ind_nn _))
    intro x hx
    obtain ⟨hmem,hn⟩ := mem_sdiff.mp hx
    simp only [U,viable,mem_filter,hmem,true_and] at hn
    push Not at hn
    obtain ⟨j,hj,hL,hij,ho⟩ := hn
    have hJ : j ∈ J := mem_filter.mpr ⟨mem_range.mpr hj,hL,hij⟩
    apply le_trans _ (single_le_sum (f := fun j => f x j w) (fun _ _ => ind_nn _) hJ)
    simp [f,ind,hmem,overload,ho]
  · rw [p.sum _ (fun x w => ∑ j ∈ J, f x j w)]
    refine (sum_le_sum (g := fun _ => (t:ℝ)*(δ i*q)) ?_).trans ?_
    · intro x hx
      rw [p.sum J (f x)]
      refine (sum_le_sum (g := fun _ => δ i * q) ?_).trans ?_
      · intro j hj
        obtain ⟨hj,hL,hij⟩ := mem_filter.mp hj
        exact joint x hx j (mem_range.mp hj) hL hij
      simp only [sum_const,nsmul_eq_mul]
      have hc : J.card ≤ t := (card_filter_le _ _).trans (le_of_eq (card_range t))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq
    simp only [sum_const,nsmul_eq_mul,mean]
    exact le_of_eq (by ring)

#print axioms pools_of_moments
#print axioms drop_bound

end
end GN53.Full.Project
