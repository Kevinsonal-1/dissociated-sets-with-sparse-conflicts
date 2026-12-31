import FreqSplit
namespace GN53.Full.Freq
noncomputable section
open Finset

/-- Uniform local estimate. The denominator M controls the smallest nonempty layer. -/
def Factor (M : ℕ) (ε : ℝ) (p : ℕ) (L : ℝ) : Prop :=
  ∀ (I : Finset ℕ) (y : ℕ → ℝ), (∀ i ∈ I, 1/(M:ℝ) ≤ y i) → (∑ i ∈ I, y i) = 1 →
    ∑ i ∈ I, ∑ j ∈ I, primeK p i j *
      (Real.sqrt (y i ^ (1+ε)) * Real.sqrt (y j ^ (1+ε))) ≤ L

theorem iterate {P s : Finset ℕ} {M : ℕ} {ε : ℝ} {L : ℕ → ℝ}
    (he : 0 < ε) (hs : ∀ a ∈ s, 0 < a) (hm : s.card ≤ M)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hL : ∀ p ∈ P, 0 ≤ L p) (hf : ∀ p ∈ P, Factor M ε p (L p))
    (hc : ∀ a ∈ s, ∀ p, val p a ≠ 0 → p ∈ P) :
    energy s s ≤ (s.card:ℝ) ^ (1+ε) * ∏ p ∈ P, L p := by
  induction P using Finset.induction_on generalizing s with
  | empty =>
    have h1 : ∀ a ∈ s, a = 1 := by
      intro a ha
      apply Nat.eq_of_factorization_eq (hs a ha).ne' one_ne_zero
      intro p
      have h : val p a = 0 := by by_contra hh; exact notMem_empty _ (hc a ha p hh)
      simpa [val] using h
    by_cases h : s.Nonempty
    · obtain ⟨a,ha⟩ := h
      have e : s = {1} := by
        ext b
        rw [mem_singleton]
        exact ⟨h1 b, fun eb => by rw [eb,← h1 a ha]; exact ha⟩
      simp [e,energy]
    · simp [not_nonempty_iff_eq_empty.mp h,energy, Real.zero_rpow (by positivity : 1+ε ≠ 0)]
  | @insert p P hp ih =>
    by_cases h : s.Nonempty
    · have n := card_pos.mpr h
      have n' : 0 < (s.card:ℝ) := by positivity
      have pp := hP p (mem_insert_self ..)
      let I := s.image (val p)
      let S := piece p s
      let y := fun i => ((S i).card:ℝ) / s.card
      have hy (i) (hi : i ∈ I) : 1/(M:ℝ) ≤ y i := by
        obtain ⟨a,ha,e⟩ := mem_image.mp hi
        have hn : 0 < (S i).card := card_pos.mpr
          ⟨strip p a,mem_image_of_mem _ (mem_filter.mpr ⟨ha,e⟩)⟩
        exact div_le_div₀ (by positivity) (by exact_mod_cast hn) n' (by exact_mod_cast hm)
      have hsum : ∑ i ∈ I, y i = 1 := by
        have hv : Set.MapsTo (val p) s I := fun _ ha => mem_image_of_mem _ ha
        simp only [y,S,piece_count,← sum_div,← Nat.cast_sum,← card_eq_sum_card_fiberwise hv]
        exact div_self n'.ne'
      have hpos : ∀ i ∈ I, ∀ a ∈ S i, 0 < a := by
        intro i _ a ha
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        exact Nat.ordCompl_pos p (hs b (mem_filter.mp hb).1).ne'
      have hprod : 0 ≤ ∏ q ∈ P, L q :=
        prod_nonneg fun q hq => hL q (mem_insert_of_mem hq)
      rw [split_energy hs pp,prod_insert hp, mul_comm (L p),← mul_assoc]
      refine layer_step (S := S) hpos (fun i _ j _ => by unfold primeK; positivity)
        (by positivity) (fun i _ => Real.sqrt_nonneg _) ?_ (hf p (mem_insert_self ..) I y hy hsum)
      intro i hi
      have hcard : (S i).card ≤ M := (piece_count p s i).le.trans ((card_filter_le _ _).trans hm)
      have cov : ∀ a ∈ S i, ∀ q, val q a ≠ 0 → q ∈ P := by
        intro a ha q hq
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        simp only [val,strip,Nat.factorization_ordCompl] at hq
        by_cases e : q = p
        · simp [e] at hq
        rw [Finsupp.erase_ne e] at hq
        exact (mem_insert.mp (hc b (mem_filter.mp hb).1 q hq)).resolve_left e
      refine (ih (hpos i hi) hcard (fun q hq => hP q (mem_insert_of_mem hq))
        (fun q hq => hL q (mem_insert_of_mem hq))
        (fun q hq => hf q (mem_insert_of_mem hq)) cov).trans_eq ?_
      have hy' : 0 ≤ y i := by unfold y; positivity
      rw [Real.sq_sqrt (by positivity), mul_right_comm, ← Real.mul_rpow (by positivity) hy',
        show (s.card:ℝ) * y i = (S i).card from mul_div_cancel₀ _ n'.ne']
    · simp [not_nonempty_iff_eq_empty.mp h,energy, Real.zero_rpow (by positivity : 1+ε ≠ 0)]

theorem bound_of_factors {M : ℕ} {ε : ℝ} {L : ℕ → ℝ} {T : Finset ℕ}
    (he : 0 < ε) (ht : ∀ p ∈ T, Nat.Prime p)
    (hL : ∀ p : ℕ, p.Prime → 0 ≤ L p) (hT : ∀ p : ℕ, p.Prime → p ∉ T → L p = 1)
    (hf : ∀ p : ℕ, p.Prime → Factor M ε p (L p)) :
    Bound M ((M:ℝ)^ε * ∏ p ∈ T, L p) := by
  apply Sharp.bound
  intro s hs hm
  let P := T ∪ s.biUnion Nat.primeFactors
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact ht p h
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp h
    exact (Nat.mem_primeFactors.mp ha).1
  have hsub : T ⊆ P := subset_union_left
  have eq : ∏ p ∈ T, L p = ∏ p ∈ P, L p :=
    prod_subset hsub (fun p h h' => hT p (hp p h) h')
  have hc (a) (ha : a ∈ s) (p) (h : val p a ≠ 0) : p ∈ P := by
    apply mem_union_right
    exact mem_biUnion.mpr ⟨a,ha,by simpa [← Nat.support_factorization, Finsupp.mem_support_iff,val] using h⟩
  refine (iterate he hs hm hp (fun p h => hL p (hp p h)) (fun p h => hf p (hp p h)) hc).trans ?_
  rw [Real.rpow_add_of_nonneg (by positivity) (by norm_num) he.le,Real.rpow_one,eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) he.le) (by positivity))
      (prod_nonneg fun p h => hL p (hp p h))

#print axioms bound_of_factors

def off (p i j : ℕ) : ℝ := if i = j then 0 else primeK p i j
def rate (p : ℕ) : ℝ := 1 / Real.sqrt p

lemma half_row {s : Finset ℕ} {i : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 3/4) (hne : ∀ j ∈ s, i ≠ j)
    (hin : Set.InjOn (fun j => Nat.dist i j - 1) s) :
    ∑ j ∈ s, t ^ Nat.dist i j ≤ 4*t := by
  let f := fun j => Nat.dist i j - 1
  have h := hasSum_geometric_of_lt_one ht (show t < 1 by linarith)
  have h' : ∑ k ∈ s.image f, t^k ≤ (1-t)⁻¹ :=
    h.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq h.tsum_eq
  rw [sum_image hin] at h'
  have e : (1-t)⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-t)]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h'.trans e) ht)
  rw [sum_mul]
  exact sum_le_sum fun j hj => by
    have hne' := hne j hj
    rw [← pow_succ,show Nat.dist i j - 1 + 1 = Nat.dist i j by unfold Nat.dist; omega]

lemma rate_bounds {p : ℕ} (hp : p.Prime) : 0 < rate p ∧ rate p ≤ 3/4 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold rate
  have h' : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨by positivity, (div_le_iff₀ h').mpr ?_⟩
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]

lemma row {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s, off p i j ≤ 8 * rate p := by
  obtain ⟨ht,hu⟩ := rate_bounds hp
  have h1 := half_row (s := s.filter fun j => j < i) (i := i) ht.le hu
    (fun j hj => (mem_filter.mp hj).2.ne') (by
      intro j hj k hk e
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      simp only [Nat.dist] at e; omega)
  have h2 := half_row (s := s.filter fun j => i < j) (i := i) ht.le hu
    (fun j hj => (mem_filter.mp hj).2.ne) (by
      intro j hj k hk e
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      simp only [Nat.dist] at e; omega)
  rw [show 8 * rate p = 4 * rate p + 4 * rate p by ring]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold off primeK rate
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]
#print axioms row

end
end GN53.Full.Freq
