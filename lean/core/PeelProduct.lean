import Peel
namespace GN53.Full.Peel
open Finset Freq Real
noncomputable section

variable {M p : ℕ} {ε R S : ℝ}

lemma outside (hM : 0 < M) (he : 0 < ε) (hR : 4096 ≤ ε^2 * R) (hr : 0 < R)
    (hp : p.Prime) (hn : p ∉ primes M R) : Sufficient M ε p 1 := by
  have h : R*M < (p:ℝ) := by
    by_contra! h
    exact hn (Nat.mem_primesLE.mpr ⟨Nat.le_floor h,hp⟩)
  have hp' := hp.pos
  refine Or.inr ⟨R/p, by positivity, scale he hR hr, le_rfl, Or.inl ?_⟩
  rwa [div_lt_div_iff₀ (by positivity) (by positivity),one_mul]

def budget (M : ℕ) (ε R S : ℝ) : ℝ :=
  ε * log M + ∑ p ∈ primes M R, weight ε R S p

theorem product_bound (hM : 0 < M) (he : 0 < ε) (hu : ε ≤ 1)
    (hR : 4096 ≤ ε^2 * R) (hr : 0 < R) (hS : R ≤ S) :
    Bound M (exp (budget M ε R S)) := by
  let T := primes M R
  let L := fun p => if p ∈ T then 1 + weight ε R S p else 1
  have ha (p : ℕ) (hp : p.Prime) : Sufficient M ε p (L p) := by
    unfold L
    split
    · exact large he hR hr hS
    next h => exact outside hM he hR hr hp h
  have hn (p : ℕ) (hp : p.Prime) : 0 ≤ L p := by
    rcases ha p hp with h|⟨_,_,_,h,_⟩
    · exact le_trans (by unfold rate; positivity) h
    · exact zero_le_one.trans h
  have ht : ∀ p ∈ T, Nat.Prime p := fun _ h => (Nat.mem_primesLE.mp h).2
  have H := bound_of_factors he ht hn (fun _ _ h => ite_eq_right h)
    (fun p hp => factor hp hM he (half he hu) (ha p hp))
  intro s hs hm
  refine (H s hs hm).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [budget, exp_add, Real.rpow_def_of_pos (by positivity), mul_comm (log _), Real.exp_sum]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun p h => hn p (ht p h)) ?_) (exp_pos _).le
  intro p hp
  dsimp [L]
  rw [ite_eq_left hp,add_comm]
  exact Real.add_one_le_exp _

#print axioms product_bound
end
end GN53.Full.Peel
