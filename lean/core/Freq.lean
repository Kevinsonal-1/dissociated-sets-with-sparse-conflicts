import Mathlib

open Finset MeasureTheory
namespace GN53.Full.Freq
noncomputable section

/-- Real parameters in manuscript order. N bounds the number of terms,
M is the block cap and h bounds each signed multiplicity. -/
def covBudget (N M h δ D : ℝ) : ℝ := (N / M + 2*h) * δ * N * D

def kernel (a b : ℕ) : ℝ := (a.gcd b : ℝ) / max (a:ℝ) (b:ℝ)

def Bound (M : ℕ) (D : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) → s.card ≤ M →
    ∑ a ∈ s, ∑ b ∈ s, kernel a b ≤ s.card * D

def Sharp (M : ℕ) (D : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) → s.card ≤ M →
    ∑ a ∈ s, ∑ b ∈ s, (a.gcd b : ℝ) / Real.sqrt ((a:ℝ)*b) ≤ s.card * D

lemma Sharp.bound {M : ℕ} {D : ℝ} (H : Sharp M D) : Bound M D := by
  intro s hs hc
  refine le_trans (sum_le_sum fun a ha => sum_le_sum fun b hb => ?_) (H s hs hc)
  have pa := hs a ha
  have pb := hs b hb
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity) (by positivity)

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s : Finset ι} {f : ι → ℕ} {Z : ι → Ω → ℝ} {M : ℕ} {δ D : ℝ}

lemma block (H : Bound M D) (hd : 0 ≤ δ)
    (hp : ∀ i ∈ s, 0 < f i) (hc : s.card ≤ M) (hi : Set.InjOn f s)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, (∫ w, Z i w * Z j w ∂μ) ≤ δ * kernel (f i) (f j)) :
    (∫ w, (∑ i ∈ s, Z i w)^2 ∂μ) ≤ δ * (s.card * D) := by
  have h := H (s.image f) (by simpa using hp) (card_image_le.trans hc)
  rw [card_image_of_injOn hi, sum_image hi] at h
  simp only [sum_image hi] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hd)
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (hint i hi'))]
  refine sum_le_sum fun i hi' => ?_
  rw [integral_finsetSum _ (hint i hi')]
  exact sum_le_sum (hcov i hi')


lemma sq_int (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ) :
    Integrable (fun w => (∑ i ∈ s, Z i w)^2) μ := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ (hint i hi)

lemma combine {k : ℕ} {g : ι → ℕ} (hg : ∀ i ∈ s, g i ∈ range k)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ)
    (h : ∀ r ∈ range k, (∫ w, (∑ i ∈ s with g i = r, Z i w)^2 ∂μ) ≤
      δ * (((s.filter fun i => g i = r).card : ℝ) * D)) :
    (∫ w, (∑ i ∈ s, Z i w)^2 ∂μ) ≤ (k:ℝ) * (δ * (s.card * D)) := by
  have hI : ∀ r ∈ range k, Integrable (fun w => (∑ i ∈ s with g i = r, Z i w)^2) μ :=
    fun _ _ => sq_int fun i hi j hj => hint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have hp (w : Ω) : (∑ i ∈ s, Z i w)^2 ≤
      (k:ℝ) * ∑ r ∈ range k, (∑ i ∈ s with g i = r, Z i w)^2 := by
    have ht := sq_sum_le_card_mul_sum_sq (s := range k)
      (f := fun r => ∑ i ∈ s with g i = r, Z i w)
    rw [card_range, sum_fiberwise_of_maps_to hg] at ht
    exact ht
  refine (integral_mono (sq_int hint) ((integrable_finsetSum _ hI).const_mul (k:ℝ)) hp).trans ?_
  rw [integral_const_mul, integral_finsetSum _ hI]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, ← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise hg]

#print axioms combine
#print axioms block
/-- Greedy colouring. Full colours and colours that already contain the same
absolute frequency are the only obstructions. -/
lemma colours {H N : ℕ} (hM : 0 < M) (hs : s.card ≤ N)
    (hm : ∀ a, (s.filter fun i => f i = a).card ≤ H) :
    ∃ g : ι → ℕ, (∀ i ∈ s, g i ∈ range (N / M + H)) ∧
      ∀ r ∈ range (N / M + H), (s.filter fun i => g i = r).card ≤ M ∧
        Set.InjOn f ↑(s.filter fun i => g i = r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hs
    obtain ⟨g,hg,hgood⟩ := ih (by omega) (fun a => le_trans
      (card_le_card (filter_subset_filter _ (subset_insert x s))) (hm a))
    let t := range (N / M + H)
    let full := t.filter fun r => M ≤ (s.filter fun i => g i = r).card
    let used := (s.filter fun i => f i = f x).image g
    have hu : used.card < H := by
      have h := hm (f x)
      rw [filter_insert, ite_eq_left rfl, card_insert_of_notMem (by simp [hx])] at h
      exact lt_of_le_of_lt card_image_le h
    have hfull : full.card ≤ N / M := by
      apply (Nat.le_div_iff_mul_le hM).mpr
      calc
        _ = ∑ _r ∈ full, M := by simp
        _ ≤ ∑ r ∈ full, (s.filter fun i => g i = r).card :=
          sum_le_sum fun r hr => (mem_filter.mp hr).2
        _ ≤ s.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
        _ ≤ N := by omega
    have hlt : (full ∪ used).card < t.card := by
      rw [show t.card = N / M + H from card_range _]
      exact lt_of_le_of_lt (card_union_le _ _) (by omega)
    obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
    rw [mem_union, not_or] at hn
    have hcap : (s.filter fun i => g i = r).card < M :=
      lt_of_not_ge fun h => hn.1 (mem_filter.mpr ⟨hr,h⟩)
    have hf : ∀ y ∈ s.filter (fun i => g i = r), f x ≠ f y := by
      intro y hy he
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact hn.2 (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,he.symm⟩,hy'⟩)
    let g' := Function.update g x r
    refine ⟨g', ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · simpa [g',t] using hr
      · have hne : y ≠ x := by rintro rfl; contradiction
        simpa [g',hne] using hg y hy
    intro j hj
    have he : (s.filter fun i => g' i = j) = (s.filter fun i => g i = j) := by
      apply filter_congr
      intro y hy
      have hne : y ≠ x := by rintro rfl; contradiction
      simp [g',hne]
    rw [filter_insert, he, show g' x = r from Function.update_self ..]
    split
    · rename_i heq
      subst j
      refine ⟨le_trans (card_insert_le ..) hcap, ?_⟩
      have hinj := (hgood r hr).2
      intro a ha b hb e
      rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
      · exact ea.trans eb.symm
      · exact (hf _ hb' ((congrArg f ea.symm).trans e)).elim
      · exact (hf _ ha' ((congrArg f eb.symm).trans e.symm)).elim
      · exact hinj ha' hb' e
    · exact hgood j hj

lemma abs_count {h : ℕ} {a : ι → ℤ}
    (hm : ∀ z, (s.filter fun i => a i = z).card ≤ h) (n : ℕ) :
    (s.filter fun i => (a i).natAbs = n).card ≤ 2*h := by
  classical
  have sub : (s.filter fun i => (a i).natAbs = n) ⊆
      (s.filter fun i => a i = n) ∪ (s.filter fun i => a i = -(n:ℤ)) := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hh : (a i).natAbs = (n:ℤ).natAbs := by simpa using e
    rcases Int.natAbs_eq_natAbs_iff.mp hh with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h'⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (hm _) (hm _)))

/-- Z is the already centered family. No independence between blocks. -/
theorem signed {h N : ℕ} {a : ι → ℤ}
    (H : Bound M D) (hD : 0 ≤ D) (hd : 0 ≤ δ) (hM : 0 < M)
    (hs : s.card ≤ N) (ha : ∀ i ∈ s, a i ≠ 0)
    (hm : ∀ z, (s.filter fun i => a i = z).card ≤ h)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ)
    (hcov : ∀ i ∈ s, ∀ j ∈ s,
      (∫ w, Z i w * Z j w ∂μ) ≤ δ * kernel (a i).natAbs (a j).natAbs) :
    (∫ w, (∑ i ∈ s, Z i w)^2 ∂μ) ≤ covBudget N M h δ D := by
  obtain ⟨g,hg,hg'⟩ := colours (f := fun i => (a i).natAbs) hM hs (abs_count hm)
  refine (combine (δ := δ) (D := D) hg hint ?_).trans ?_
  rotate_left
  · have hk : ((N / M : ℕ):ℝ) ≤ (N:ℝ) / M := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < M)).mpr
      exact_mod_cast Nat.div_mul_le_self N M
    unfold covBudget
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul (add_le_add_left hk _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hD) hd) (by positivity) (by positivity)
  · intro r hr
    obtain ⟨hc,hi⟩ := hg' r hr
    exact block (f := fun i => (a i).natAbs) H hd (fun i hi' => Int.natAbs_pos.mpr (ha i (mem_filter.mp hi').1)) hc hi
      (fun i hi' j hj => hint i (mem_filter.mp hi').1 j (mem_filter.mp hj).1)
      (fun i hi' j hj => hcov i (mem_filter.mp hi').1 j (mem_filter.mp hj).1)

#print axioms signed
end
end GN53.Full.Freq
