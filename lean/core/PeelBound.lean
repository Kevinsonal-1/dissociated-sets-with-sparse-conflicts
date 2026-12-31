import PeelTail
namespace GN53.Full.Peel
open Finset Real Freq
noncomputable section
variable {ε R S : ℝ} {M k : ℕ}

def loss (M k : ℕ) (ε R S : ℝ) :=
  ε * log M + 32 * √(Nat.primeCounting ⌊S⌋₊ : ℝ) + 256*k + 512 / (ε * log (S/R))

theorem explicit_bound (hM : 0 < M) (he : 0 < ε) (hu : ε ≤ 1)
    (hR : 4096 ≤ ε^2 * R) (hr : 1 ≤ R) (hs : R < S)
    (hk : R * M ≤ S ^ (2^k : ℕ)) :
    Bound M (exp (loss M k ε R S)) := by
  have hr' : 0 < R := by linarith
  let t := primes M R
  let A := t.filter fun p : ℕ => (p:ℝ) ≤ S
  have hp (p) (h : p ∈ t) := Nat.mem_primesLE.mp h
  have sub : A ⊆ Nat.primesLE ⌊S⌋₊ := fun p h => Nat.mem_primesLE.mpr
    ⟨Nat.le_floor (mem_filter.mp h).2,(hp p (mem_filter.mp h).1).2⟩
  have hc := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  have hsmall : ∑ p ∈ A, weight ε R S p ≤ 32 * √(Nat.primeCounting ⌊S⌋₊ : ℝ) := by
    have h := roots A (fun p h => (hp p (mem_filter.mp h).1).2.pos)
    have hn := Real.sqrt_le_sqrt (show (A.card:ℝ) ≤ Nat.primeCounting ⌊S⌋₊ by exact_mod_cast hc)
    refine le_trans (sum_le_sum (g := fun p => 16 * rate p)
      (fun p ha => by rw [weight,ite_eq_left (mem_filter.mp ha).2])) ?_
    rw [← mul_sum]
    linarith
  have hlarge := tail he hr hs k le_rfl (t.filter fun p : ℕ => ¬(p:ℝ) ≤ S) (by
    intro p h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact ⟨(hp p ha).2,lt_of_not_ge hb,(Nat.le_floor_iff (by positivity)).mp (hp p ha).1 |>.trans hk⟩)
  intro s h hm
  refine (product_bound hM he hu hR hr' hs.le s h hm).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  unfold loss budget
  rw [← sum_filter_add_sum_filter_not t (fun p : ℕ => (p:ℝ) ≤ S)]
  unfold A at hsmall
  linarith only [hsmall,hlarge]

#print axioms explicit_bound
end
end GN53.Full.Peel
