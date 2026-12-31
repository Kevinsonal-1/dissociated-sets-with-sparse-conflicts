import Mathlib
/- GN53 V5. Real-valued vertices, derived from our archived Resolve and SharpGreedy
   at Kevinsonal-1/goldbach-gn54-gn55-partial-results e7afb46548467c54c4d76ceb9de621893c97b468.
   Only the slot index remains natural. -/
/- Selecting an independent transversal by fixing one coordinate at a time.
   Ambient pools may overlap. Conflicts on the diagonal are ignored here.
   In the final application, distinctness follows from the gap criterion. -/
namespace GN53.Full.Pick
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable (C : ℝ → ℝ → Prop)
def edge (x y : ℝ) : ℝ := if x ≠ y ∧ (C x y ∨ C y x) then 1 else 0
def count (U V : Finset ℝ) : ℝ := ∑ x ∈ U, ∑ y ∈ V, edge C x y
def density (U V : Finset ℝ) : ℝ := count C U V / (U.card * (V.card:ℝ))
def energy (A : ℕ → Finset ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ range d, ∑ i ∈ range j, density C (A i) (A j)

lemma edge_nonneg (x y : ℝ) : 0 ≤ edge C x y := by unfold edge; split <;> norm_num
lemma count_nonneg (U V : Finset ℝ) : 0 ≤ count C U V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg C _ _
lemma density_nonneg (U V : Finset ℝ) : 0 ≤ density C U V :=
  div_nonneg (count_nonneg C _ _) (by positivity)

lemma average_left (U V : Finset ℝ) (hu : 0 < U.card) :
    ∑ x ∈ U, density C {x} V = U.card * density C U V := by
  have h : (U.card:ℝ) ≠ 0 := by positivity
  simp only [density,count,sum_singleton,card_singleton,Nat.cast_one,one_mul,← sum_div]
  rw [← div_div, mul_div_assoc',mul_div_cancel₀ _ h]

lemma density_symm (U V : Finset ℝ) : density C U V = density C V U := by
  unfold density count
  rw [sum_comm,mul_comm (U.card:ℝ)]
  refine congrArg (fun t : ℝ => t / _) (sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_)
  unfold edge
  split_ifs <;> first | rfl | tauto

lemma average_pair (A : ℕ → Finset ℝ) (i j t : ℕ) (hij : i < j)
    (ht : 0 < (A t).card) :
    ∑ x ∈ A t, density C (Function.update A t {x} i) (Function.update A t {x} j) =
      (A t).card * density C (A i) (A j) := by
  by_cases hi : i = t
  · subst t
    simp_rw [Function.update_self,Function.update_of_ne hij.ne']
    exact average_left C _ _ ht
  by_cases hj : j = t
  · subst t
    simp_rw [Function.update_self,Function.update_of_ne hij.ne]
    rw [density_symm C (A i) (A j)]
    simp_rw [density_symm C (A i) _]
    exact average_left C _ _ ht
  simp [Function.update_of_ne hi,Function.update_of_ne hj]

lemma improve (A : ℕ → Finset ℝ) {t : ℕ} (ht : 0 < (A t).card) (d : ℕ) :
    ∃ x ∈ A t, energy C (Function.update A t {x}) d ≤ energy C A d := by
  have he : ∑ x ∈ A t, energy C (Function.update A t {x}) d =
      (A t).card * energy C A d := by
    unfold energy
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i hi => average_pair C A i j t (mem_range.mp hi) ht
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty (card_pos.mp ht) hn
  rw [he,sum_const,nsmul_eq_mul] at hh
  exact (lt_irrefl _ hh)

lemma resolve_aux (A : ℕ → Finset ℝ) (d : ℕ) (ha : ∀ i < d, 0 < (A i).card)
    (t : ℕ) (ht : t ≤ d) :
    ∃ V : ℕ → Finset ℝ, energy C V d ≤ energy C A d ∧
      (∀ i < t, ∃ x ∈ A i, V i = {x}) ∧ ∀ i ≥ t, V i = A i := by
  induction t with
  | zero => exact ⟨A,le_rfl,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨V,he,hf,hg⟩ := ih (by omega)
    obtain ⟨x,hx,hx'⟩ := improve C V (t:=t) (by rw [hg t le_rfl]; exact ha t ht) d
    refine ⟨Function.update V t {x},hx'.trans he,?_,?_⟩
    · intro i hi
      by_cases hit : i = t
      · subst i
        rw [hg t le_rfl] at hx
        exact ⟨x,hx,Function.update_self _ _ _⟩
      rw [Function.update_of_ne hit]
      exact hf i (by omega)
    · intro i hi
      rw [Function.update_of_ne (show i ≠ t by omega)]
      exact hg i (by omega)

theorem resolve (A : ℕ → Finset ℝ) (d : ℕ) (ha : ∀ i < d, 0 < (A i).card)
    (h : energy C A d < 1) :
    ∃ x : ℕ → ℝ, (∀ i < d, x i ∈ A i) ∧ ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  obtain ⟨V,he,hf,_⟩ := resolve_aux C A d ha d le_rfl
  choose! x hx hv using hf
  have hs (i j : ℕ) (hij : i < j) (hj : j < d) : edge C (x i) (x j) < 1 := by
    have ht := single_le_sum (f:=fun k => ∑ l ∈ range k, density C (V l) (V k))
      (fun _ _ => sum_nonneg (fun _ _ => density_nonneg C _ _)) (mem_range.mpr hj)
    have hu := single_le_sum (f:=fun l => density C (V l) (V j))
      (fun _ _ => density_nonneg C _ _) (mem_range.mpr hij)
    have hw := (hu.trans ht).trans_lt (he.trans_lt h)
    simpa [hv i (by omega),hv j hj,density,count] using hw
  refine ⟨x,hx,?_⟩
  intro i hi j hj hn hd hc
  rcases hn.lt_or_gt with hij|hji
  · simpa [edge,hd,hc] using hs i j hij hj
  · simpa [edge,hd.symm,hc] using hs j i hji hi

#print axioms resolve
end
end GN53.Full.Pick

/- Adapted from knapsack-quad/Greedy.lean with a variable edge budget. Low slots are resolved with GN53.Full.Pick.resolve.
   High slots are filled in order after discarding vertices with excessive
   forward degree. This deterministic step does not assume independence. -/
namespace GN53.Full.Pick.Sharp
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (rate : ℝ) (C : ℝ → ℝ → Prop) (A : ℕ → Finset ℝ) (μ : ℕ → ℝ) {L d : ℕ}

def viable (rate : ℝ) (C : ℝ → ℝ → Prop) (A : ℕ → Finset ℝ) (μ : ℕ → ℝ)
    (L d i : ℕ) : Finset ℝ :=
  (A i).filter fun x => ∀ j < d, L ≤ j → i < j →
    (∑ y ∈ A j, edge C x y) ≤ rate * μ j

lemma low_energy (hL : L ≤ d) (hm : ∀ i < d, 0 < μ i)
    (hn : ∀ i < d, μ i / 4 < (viable rate C A μ L d i).card)
    (he : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * count C (A i) (A j) / (μ i * μ j)) < 1) :
    energy C (viable rate C A μ L d) L < 1 := by
  apply lt_of_le_of_lt _ he
  unfold energy
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  have hjd := lt_of_lt_of_le (mem_range.mp hj) hL
  have hid := lt_trans (mem_range.mp hi) hjd
  have hsub (r : ℕ) : viable rate C A μ L d r ⊆ A r := filter_subset _ _
  have hc : count C (viable rate C A μ L d i) (viable rate C A μ L d j) ≤ count C (A i) (A j) := by
    unfold count
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (hsub i)
      (fun _ _ _ => sum_nonneg fun _ _ => edge_nonneg C _ _))
    exact fun _ _ => sum_le_sum_of_subset_of_nonneg (hsub j) (fun _ _ _ => edge_nonneg C _ _)
  have hmi := hm i hid
  have hmj := hm j hjd
  have hvi := hn i hid
  have hvj := hn j hjd
  have hpi : 0 < ((viable rate C A μ L d i).card : ℝ) := lt_trans (by positivity) hvi
  have hpj : 0 < ((viable rate C A μ L d j).card : ℝ) := lt_trans (by positivity) hvj
  unfold density
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul hvi.le hvj.le (by positivity) hpi.le
  have hu := mul_le_mul_of_nonneg_left ht (count_nonneg C (A i) (A j))
  linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hmi.le hmj.le)]

lemma next_point {j : ℕ} (hj : j < d) (hl : L ≤ j)
    (hn : (j : ℝ) * (rate * μ j) < (viable rate C A μ L d j).card)
    {x : ℕ → ℝ} (hx : ∀ i < j, x i ∈ viable rate C A μ L d i) :
    ∃ y ∈ viable rate C A μ L d j, ∀ i < j, edge C (x i) y < 1 := by
  have hs : (∑ y ∈ viable rate C A μ L d j, ∑ i ∈ range j, edge C (x i) y) ≤ (j : ℝ) * (rate * μ j) := by
    rw [sum_comm]
    have hu : (∑ i ∈ range j, ∑ y ∈ viable rate C A μ L d j, edge C (x i) y)
        ≤ ∑ _i ∈ range j, rate * μ j := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hv := (mem_filter.mp (hx i hi')).2 j hj hl hi'
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => edge_nonneg C _ _)) hv
    refine hu.trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  by_contra! h
  have h' : ∑ _y ∈ viable rate C A μ L d j, (1:ℝ) ≤
      ∑ y ∈ viable rate C A μ L d j, ∑ i ∈ range j, edge C (x i) y := by
    refine sum_le_sum fun y hy => ?_
    obtain ⟨i,hi,ht⟩ := h y hy
    exact ht.trans (single_le_sum (f:=fun i => edge C (x i) y)
      (fun _ _ => edge_nonneg C _ _) (mem_range.mpr hi))
  have h'' := h'.trans hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at h''
  exact (not_lt.mpr h'') hn

theorem prune_greedy (hL : L ≤ d) (hm : ∀ i < d, 0 < μ i)
    (hn : ∀ i < d, μ i / 4 < (viable rate C A μ L d i).card)
    (htop : ∀ j < d, L ≤ j → (j:ℝ) * (rate * μ j) < (viable rate C A μ L d j).card)
    (he : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * count C (A i) (A j) / (μ i * μ j)) < 1) :
    ∃ x : ℕ → ℝ, (∀ i < d, x i ∈ A i) ∧
      ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  have ha (i : ℕ) (hi : i < L) : 0 < (viable rate C A μ L d i).card := by
    have hi' := hi.trans_le hL
    have hmi := hm i hi'
    have hp : 0 < ((viable rate C A μ L d i).card : ℝ) := lt_trans (by positivity) (hn i hi')
    exact_mod_cast hp
  have go (t : ℕ) (ht : L ≤ t) (hd : t ≤ d) :
      ∃ x : ℕ → ℝ, (∀ i < t, x i ∈ viable rate C A μ L d i) ∧
        ∀ i < t, ∀ j < t, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
    induction t, ht using Nat.le_induction with
    | base => exact resolve C _ L ha (low_energy rate C A μ hL hm hn he)
    | succ t ht ih =>
      obtain ⟨x,hx,hc⟩ := ih (by omega)
      obtain ⟨y,hy,hy'⟩ := next_point rate C A μ hd ht (htop t hd ht) hx
      refine ⟨Function.update x t y,?_,?_⟩
      · intro i hi
        by_cases h : i = t
        · subst i
          simpa using hy
        rw [Function.update_of_ne h]
        exact hx i (by omega)
      · intro i hi j hj hij hxy hbad
        by_cases hit : i = t
        · subst i
          rw [Function.update_self,Function.update_of_ne hij.symm] at hxy hbad
          simpa [edge,hxy.symm,hbad] using hy' j (by omega)
        by_cases hjt : j = t
        · subst j
          rw [Function.update_self,Function.update_of_ne hij] at hxy hbad
          simpa [edge,hxy,hbad] using hy' i (by omega)
        rw [Function.update_of_ne hit,Function.update_of_ne hjt] at hxy hbad
        exact hc i (by omega) j (by omega) hij hxy hbad
  obtain ⟨x,hx,hc⟩ := go d hL le_rfl
  exact ⟨x,fun i hi => (mem_filter.mp (hx i hi)).1,hc⟩

lemma last_margin {t : ℝ} (ht : 4 ≤ t) :
    (t-1) * (1 / (t-1+1/t) + 1/t^4) < 1-2/t^4 := by
  have hp : 0 < t := by linarith
  have hq : 0 < t-1+1/t := by have := one_div_pos.mpr hp; linarith
  have hden : 0 < t * (t-1) + 1 := by nlinarith
  field_simp

  nlinarith [mul_nonneg (show 0 ≤ t-4 by linarith) (show 0 ≤ t^3 by positivity),
    mul_nonneg (show 0 ≤ t-4 by linarith) (show 0 ≤ t^2 by positivity),
    pow_le_pow_left₀ (show 0 ≤ (4:ℝ) by norm_num) ht 3]

#print axioms prune_greedy
#print axioms last_margin
end
end GN53.Full.Pick.Sharp



