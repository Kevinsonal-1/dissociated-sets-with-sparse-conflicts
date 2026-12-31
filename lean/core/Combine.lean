import Numeric
import PeelFinal
import ParallelEvent
import SievePlan
namespace GN53.Full.Ledger
noncomputable section
open Finset Project Sieve Filter
open scoped Classical
set_option maxHeartbeats 2400000

/-- Scalar size requirements. The only input about the first sieve is the
uniform failure probability of a single fixed U, not a simultaneous assertion. -/
structure Bounds (B F t L : ℕ) (R : Finset ℝ) (e h A q c : ℝ) : Prop where
  size : Size B F t R L e h A q
  pos : 0 < h
  conc : ∀ U ⊆ R, prob (fun z => ¬ regular B t e (draw z) U) ≤ c
  prob_sum : c + R.card*c/h + R.card*(64/((t^12:ℕ):ℝ))/h < 3/4

theorem together {Q R P : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L : ℕ}
    {e h A q c : ℝ} (hb : 1 ≤ B) (ht : 4 ≤ t) (hp : P.card ≤ (2*B+1)^F)
    (ins : Instance Q N D) (sub : R ⊆ Q) (hr : Room t D R.card)
    (bound : Freq.Bound ((B+1)^t) A) (ha : 0 ≤ A) (ok : Bounds B F t L R e h A q c) :
    Nonempty (Pools B t N R P) := by
  obtain ⟨X,hX,hR⟩ := band ins sub ok.size.large
  have hm : 0 < R.card := lt_of_lt_of_le (by norm_num) ok.size.large
  have hp' : prob (fun z => ¬ Parallel.good R X z) ≤ 1/4 := Parallel.bad_prob hX hR hm
  obtain ⟨z,success,good⟩ := simultaneous (B:=B) (e:=e) ins sub ok.size.large ht
    ok.pos (Parallel.good R X) (Parallel.bad_meas R X)
    (fun U _ => measurable_failure B t e U) ok.conc (by linarith only [hp',ok.prob_sum])
  exact assemble hb ht hp ins sub hr bound ha ok.size success
    (fun i j => Parallel.directed_bound (fun x hx y hy => ins.dist x (sub hx) y (sub hy))
      hX hR good B t F i j e N)

def ScalarSieve (B : ℕ) := ∀ F : ℕ, ∃ (K : ℕ) (η : ℝ), 1 ≤ K ∧ 0 < η ∧
  ∀ᶠ t : ℕ in atTop, ∀ R : Finset ℝ,
    spaced R → (∀ x ∈ R, 8 ≤ x) → K*(B+1)^t ≤ R.card →
    ∃ L e h q c, Bounds B F t L R e h (Real.exp (η*Real.sqrt t)) q c

theorem supply {B : ℕ} (hb : 1 ≤ B) (h : ScalarSieve B) : Supply B := by
  intro F
  obtain ⟨K,η,hK,hη,h⟩ := h F
  have hB : 1 < B+1 := by omega
  obtain ⟨t₀,crit⟩ := eventually_atTop.1
    ((h.and (Peel.eventual_bound hB hη)).and (eventually_ge_atTop 4))
  refine ⟨K,t₀,hK,?_⟩
  intro Q N D ins R sub P hp t ht hm hr
  obtain ⟨⟨hs,hg⟩,ht4⟩ := crit t ht
  have large : 10 ≤ R.card := by
    refine le_trans ?_ hm
    calc
      10 ≤ 1 * 2^4 := by norm_num
      _ ≤ K * (B+1)^t := Nat.mul_le_mul hK ((Nat.pow_le_pow_left hB 4).trans (Nat.pow_le_pow_right (by omega) ht4))
  obtain ⟨X,hX,hR⟩ := band ins sub large
  obtain ⟨L,e,u,q,c,ok⟩ := hs R (fun x hx y hy => ins.dist x (sub hx) y (sub hy))
    (fun x hx => hX.trans (hR x hx).1) hm
  exact together hb ht4 hp ins sub hr hg (Real.exp_pos _).le ok

theorem main {B : ℕ} (hb : 1 ≤ B) (C : ℕ) (h : ScalarSieve B) : Reduction B C :=
  chain hb C (supply hb h)
#print axioms together
#print axioms supply
#print axioms main
end
end GN53.Full.Ledger
