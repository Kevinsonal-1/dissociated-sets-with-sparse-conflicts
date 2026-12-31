import Ledger
namespace GN53.Full.Ledger
noncomputable section
open Finset Project Sieve Torus
set_option maxHeartbeats 2600000

variable {Q R P : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L : ℕ}
  {s : Slopes} {e h : ℝ}

/-- All size assumptions for one finite problem. None depend on the chosen slopes. -/
structure Size (B F t : ℕ) (R : Finset ℝ) (L : ℕ) (e h A q : ℝ) : Prop where
  num : Sieve.Numeric B F t L R e h
  cut : L ≤ t
  hq : 0 ≤ q
  large : 10 ≤ R.card
  tail : ∀ j < t, L ≤ j →
    Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A ≤
      q * (τ t * floorMass B F t R j / 2)^2
  small : limit (floorMass B F t R)
    (fun i => width B t (eps B F) i * (32256 * R.card)) L t q < 7/8

def Cheap (B F t : ℕ) (w : Marks B R) := ∀ i j,
  pairs (directed w t (eps B F) i j) (w.pool i) (w.pool j) ≤
    width B t (eps B F) i * (32256 * R.card)

theorem assemble {A q : ℝ} (hb : 1 ≤ B) (ht : 4 ≤ t) (hp : P.card ≤ (2*B+1)^F)
    (ins : Instance Q N D) (sub : R ⊆ Q) (hr : Room t D R.card)
    (bound : Freq.Bound ((B+1)^t) A) (ha : 0 ≤ A) (sz : Size B F t R L e h A q)
    (ok : Success B t e h s R N) (cheap : Cheap B F t (marks B t e s R N)) :
    Nonempty (Pools B t N R P) := by
  let w := marks B t e s R N
  let k := directed w t (eps B F)
  have g : Cond.Geometry w t := geom ins sub sz.large
  have wd := width_pos hb F t
  have mass := fun i hi => Sieve.mass ok sz.num ht hb sz.large (i:=i) hi
  refine square_pools w hb ht hp sz.cut sz.hq mass
    (fun _ hi _ hx => g.hit hb hi hx (eps_pos B F) (eps_small B F)) k ?_ ?_ ?_ ?_
  · intro i j x y
    unfold k directed
    split
    · exact div_nonneg (wd i).le (by positivity)
    · exact le_rfl
  · intro j hj i hi x hx y hy
    exact directed_corr g hb (by omega : i < t) hj hx hy F
  · intro i hi x hx j hj hj' hij
    have hov := sz.tail j hj hj'
    have hjp : 0 < floorMass B F t R j := pos hb F t j sz.large
    have hle := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (floor_le hb ht ok sz.num hj) (slack ht).1.le)
      (by norm_num : (0:ℝ) ≤ 2)
    have hvar := hov.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg (mul_pos (slack ht).1 hjp).le (by norm_num)) hle 2) sz.hq)
    exact Cond.joint_box g hb ht hi hx (eps_pos B F) (eps_small B F)
      (ν:=Torus.unit) (W:=Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A)
      ⟨hjp.trans_le (floor_le hb ht ok sz.num hj), (wd j).le,
        Freq.moment bound ha (wd j).le (by positivity) (arcs hb F t j hj) _ _,
        Sieve.room ok sz.num ins sub ht hr hb hx hj hj',hvar⟩
  refine lt_of_le_of_lt ?_ sz.small
  exact budget_le (w:=w) sz.cut ht (fun i _ => pos hb F t i sz.large)
    (fun _ hi => floor_le hb ht ok sz.num hi) (fun i => (wd i).le)
    (fun i => mul_nonneg (wd i).le (by positivity)) k cheap
    (fun i _ hj => edges_bound ins sub ht hr ok sz.num i hj)

#print axioms assemble
end
end GN53.Full.Ledger
