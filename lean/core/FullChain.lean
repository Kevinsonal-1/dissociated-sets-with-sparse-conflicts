import SieveFinal
namespace GN53.Full
noncomputable section
open Filter Ledger Sieve
set_option maxHeartbeats 3800000

theorem scalar {B : ℕ} (hb : 1 ≤ B) : ScalarSieve B := Sieve.scalar_closed hb

theorem fullSupply {B : ℕ} (hb : 1 ≤ B) : Supply B :=
  Ledger.supply hb (scalar hb)

theorem fullExpansion {B : ℕ} (hb : 1 ≤ B) : Expansion B :=
  expand_of_supply hb (fullSupply hb)

/-- Uniform high-order to two-point reduction on the original real pool. -/
theorem fullReduction {B : ℕ} (hb : 1 ≤ B) (C : ℕ) : Reduction B C :=
  reduce hb C (fullExpansion hb)

theorem realWindow {B : ℕ} (hb : 1 ≤ B) (C : ℝ) :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
      K*(B+1)^d ≤ Q.card →
      (d:ℝ)^2 * (((d-1:ℕ):ℝ)*D) ≤ (d:ℝ)^2*Q.card + C*D →
      (Goal Q N B d ↔ Binary Q N B d) := by
  obtain ⟨K,d₀,hK,h⟩ := fullReduction hb ⌈C⌉₊
  refine ⟨K,d₀,hK,?_⟩
  intro Q N D d ins hd hm hw
  apply h Q N D d ins hd hm
  have hh := hw.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg D)))
  exact_mod_cast hh

#print axioms realWindow
#print axioms scalar
#print axioms fullSupply
#print axioms fullExpansion
#print axioms fullReduction
end
end GN53.Full
