import Sieve
namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000
variable {Ω : Type*} (p : Avg Ω) (z : Ω → Slopes) {x : ℝ} {q T : ℕ}

lemma rounded_range {u : ℝ} (hu : 1/8 ≤ u ∧ u ≤ 1/4) (hx : 8 ≤ x) :
    0 < rounded (u*x) ∧ (rounded (u*x):ℝ) ≤ x := by
  unfold rounded
  have h := Int.floor_le (u*x+1/2)
  have h' := Int.lt_floor_add_one (u*x+1/2)
  constructor
  · have : (0:ℝ) < ⌊u*x+1/2⌋ := by nlinarith [hu.1]
    exact_mod_cast this
  nlinarith [hu.2]

lemma idx {n : ℤ} (hn : 0 < n ∧ (n:ℝ) ≤ x) (hq : 0 < q) (hd : (q:ℤ) ∣ n) :
    ∃ k ∈ range ⌊x / q⌋₊, n = (q:ℤ) * ((k:ℤ)+1) := by
  obtain ⟨k,rfl⟩ := hd
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hk : 0 < k := pos_of_mul_pos_right hn.1 hq'.le
  refine ⟨k.toNat-1,mem_range.mpr ?_,by congr 1; omega⟩
  have le : k.toNat ≤ ⌊x/q⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity : (0:ℝ) < q),mul_comm]
    have he : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
    rw [he,← Int.cast_natCast,← Int.cast_mul]
    exact hn.2
  omega

theorem multiples (hx : 8 ≤ x) (hq : 0 < q)
    (atom : ∀ i j : ℤ, p.E (fun w => ind (a (z w) x = i ∧ b (z w) x = j)) ≤ 64/x^2) :
    p.E (fun w => ind ((q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x)) ≤ 64/(q:ℝ)^2 := by
  let S := range ⌊x/q⌋₊
  let m (k : ℕ) := (q:ℤ)*((k:ℤ)+1)
  let f (k : ℕ × ℕ) (w : Ω) := ind (a (z w) x = m k.1 ∧ b (z w) x = m k.2)
  refine le_trans (b := p.E (fun w => ∑ k ∈ S ×ˢ S, f k w)) ?_ ?_
  · apply p.mono
    intro w
    by_cases h : (q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x
    · obtain ⟨i,hi,ei⟩ := idx (rounded_range (z w).hu hx) hq h.1
      obtain ⟨j,hj,ej⟩ := idx (rounded_range (z w).hv hx) hq h.2
      have hk : (i,j) ∈ S ×ˢ S := mem_product.mpr ⟨hi,hj⟩
      refine le_trans ?_ (single_le_sum (f := fun k => f k w) (fun _ _ => ind_nn _) hk)
      change a (z w) x = m i at ei
      change b (z w) x = m j at ej
      rw [show ind ((q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x) = 1 by simp [ind,h]]
      simp [f,ind,ei,ej]
    rw [show ind ((q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x) = 0 by simp [ind,h]]
    exact sum_nonneg fun _ _ => ind_nn _
  rw [p.sum _ f]
  refine (sum_le_sum (g := fun _ => 64 / x^2) (fun k _ => atom (m k.1) (m k.2))).trans ?_
  simp only [S,card_product,card_range,sum_const,nsmul_eq_mul,Nat.cast_mul]
  have xp : 0 < x := by linarith
  have d := Nat.floor_le (show 0 ≤ x/q by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) d)
    (by positivity : 0 ≤ 64 / x^2)).trans ?_
  exact le_of_eq (by field_simp)

theorem gcd_tail (hx : 8 ≤ x) (ht : 0 < T)
    (atom : ∀ i j : ℤ, p.E (fun w => ind (a (z w) x = i ∧ b (z w) x = j)) ≤ 64/x^2) :
    p.E (fun w => ind (T < Int.gcd (a (z w) x) (b (z w) x))) ≤ 64/(T:ℝ) := by
  let d (k : ℕ) := T + k + 1
  let f (k : ℕ) (w : Ω) := ind ((d k:ℤ) ∣ a (z w) x ∧ (d k:ℤ) ∣ b (z w) x)
  refine le_trans (b := p.E (fun w => ∑ k ∈ range ⌊x⌋₊, f k w)) ?_ ?_
  · apply p.mono
    intro w
    let g := Int.gcd (a (z w) x) (b (z w) x)
    change ind (T < g) ≤ _
    by_cases h : T < g
    · have hg : 0 < g := by omega
      have hga : (g:ℤ) ∣ a (z w) x := Int.gcd_dvd_left _ _
      have hgb : (g:ℤ) ∣ b (z w) x := Int.gcd_dvd_right _ _
      have hu : g ≤ ⌊x⌋₊ := by
        apply Nat.le_floor
        have h₁ : 0 < a (z w) x ∧ (a (z w) x:ℝ) ≤ x := rounded_range (z w).hu hx
        have h₂ := Int.le_of_dvd h₁.1 hga
        exact le_trans (by exact_mod_cast h₂ : (g:ℝ) ≤ a (z w) x) h₁.2
      have hk : g-T-1 ∈ range ⌊x⌋₊ := mem_range.mpr (by omega)
      have he : d (g-T-1) = g := by unfold d; omega
      refine le_trans ?_ (single_le_sum (f := fun k => f k w) (fun _ _ => ind_nn _) hk)
      simp [f,he,ind,h,hga,hgb]
    rw [show ind (T < g) = 0 by simp [ind,h]]
    exact sum_nonneg fun _ _ => ind_nn _
  rw [p.sum _ f]
  let r (k : ℕ) := (64:ℝ)/(T+k:ℝ)
  refine (sum_le_sum (g := fun k => r k - r (k+1)) ?_).trans ?_
  · intro k _
    refine (multiples p z hx (show 0 < d k by unfold d; omega) atom).trans ?_
    unfold r d
    push_cast
    have hp : (0:ℝ) < T+k := by positivity
    rw [← add_assoc (T:ℝ) (k:ℝ) 1]
    field_simp
    linarith
  rw [sum_range_sub']
  unfold r
  simp only [Nat.cast_zero,add_zero]
  exact sub_le_self _ (by positivity)

#print axioms multiples
#print axioms gcd_tail
end
end GN53.Full.Sieve
