import ProjectLaw
import Assemble
namespace GN53.Full.Project
noncomputable section
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 2000000

variable {B t F L : ℕ} {R P : Finset ℝ} (w : Marks B R)
    {N : ℝ → Finset ℝ} {q : ℝ}
    (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]

lemma hits_meas (t : ℕ) (η : ℝ) (i : ℕ) (x : ℝ) :
    MeasurableSet {z | x ∈ w.hits t η z i} := by
  simp only [Marks.hits,mem_filter]
  have h : Measurable (fun z => Int.fract (w.raw z x)) := by
    unfold Marks.raw
    fun_prop
  exact (MeasurableSet.const _).inter ((measurableSet_lt measurable_const h).inter
    (measurableSet_le h measurable_const))

lemma bad_meas (η s : ℝ) : MeasurableSet {z | w.bad η s z} := by
  unfold Marks.bad
  rw [Set.ofPred_and]
  apply MeasurableSet.inter (MeasurableSet.const _)
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro l
  apply measurableSet_lt _ measurable_const
  fun_prop

def risk (ν : Measure (ℝ × ℝ)) (η : ℝ) (a b : ℤ) :=
  ∫ z, ind (∃ l : ℤ, |z.1*a+z.2*b+l| < η) ∂ν

omit [IsProbabilityMeasure ν] in
lemma offset_bound {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ a b : ℤ, (a,b) ≠ (0,0) → risk ν η a b ≤ 2*η) (s : ℝ) :
    (∫ z, ind (w.bad η s z) ∂ν) ≤ 2*η := by
  by_cases hz : w.offset s = (0,0)
  · simp [Marks.bad,hz,ind,hη]
  simp only [Marks.bad, ne_eq, hz, not_false_eq_true, true_and]
  exact h _ _ hz

def costs (w : Marks B R) (F t : ℕ) (N : ℝ → Finset ℝ)
    (k : ℕ → ℕ → ℝ → ℝ → ℝ) (i j : ℕ) :=
  width B t (eps B F) i * width B t (eps B F) j *
    Pick.count (Adj N) (w.pool i) (w.pool j) + pairs (k i j) (w.pool i) (w.pool j)

theorem of_integrals (hb : 1 ≤ B) (ht : 4 ≤ t) (hp : P.card ≤ (2*B+1)^F)
    (cut : L ≤ t) (hq : 0 ≤ q) (mass : ∀ i < t, 0 < (w.pool i).card)
    (off : ∀ a b : ℤ, (a,b) ≠ (0,0) → risk ν (eps B F) a b ≤ 2*eps B F)
    (hit : ∀ i < t, ∀ x ∈ w.pool i,
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) ∂ν) = width B t (eps B F) i)
    (k : ℕ → ℕ → ℝ → ℝ → ℝ)
    (nn : ∀ i j x y, 0 ≤ k i j x y)
    (corr : ∀ j < t, ∀ i, (i = j ∨ i < j ∧ j < L) →
      ∀ x ∈ w.pool i, ∀ y ∈ w.pool j,
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) * ind (y ∈ w.hits t (eps B F) z j) ∂ν) ≤
        width B t (eps B F) i * width B t (eps B F) j + k i j x y)
    (joint : ∀ i < t, ∀ x ∈ w.pool i, ∀ j < t, L ≤ j → i < j →
      (∫ z, ind (x ∈ w.hits t (eps B F) z i ∧
        overload N (w.hits t (eps B F)) (w.mean F t) t x j z) ∂ν) ≤ width B t (eps B F) i*q)
    (small : budget (w.mean F t) (fun i => pairs (k i i) (w.pool i) (w.pool i))
      (costs w F t N k) L t q < 7/8) :
    Nonempty (Pools B t N R P) := by
  let V := w.hits t (eps B F)
  have sub (i : ℕ) (z : ℝ × ℝ) : V z i ⊆ w.pool i := filter_subset _ _
  obtain ⟨p,law⟩ := projection_law ν (t := t) (R := R) (P := P)
    (V := V) (bad := w.bad (eps B F)) (fun z i _ => (sub i z).trans (w.inside i))
    (fun i _ x _ => hits_meas w t _ i x) (fun s _ => bad_meas w _ s)
  have pair (j : ℕ) (hj : j < t) (i : ℕ) (hi : i = j ∨ i < j ∧ j < L)
      (x : ℝ) (hx : x ∈ w.pool i) (y : ℝ) (hy : y ∈ w.pool j) :
      p.E (fun z => ind (x ∈ V z i) * ind (y ∈ V z j)) ≤
        width B t (eps B F) i * width B t (eps B F) j + k i j x y := by
    have hi' : i < t := by omega
    rw [law _ (fun a b h _ => by rw [h i hi',h j hj])]
    exact corr j hj i hi x hx y hy
  refine of_moments hb ht hp (w := w)
    ⟨p,_,_,L,q,cut,hq,mass,?_,?_,?_,?_,small⟩
  · intro s hs
    rw [law _ (fun a b _ h => by rw [h s hs])]
    exact offset_bound w ν (eps_pos B F).le off s
  · intro i hi
    apply variance p (sub i) (a := width B t (eps B F) i) ?_
      (fun x _ y _ => nn i i x y) (pair i hi i (.inl rfl))
    intro x hx
    rw [law _ (fun a b h _ => by rw [h i hi])]
    exact hit i hi x hx
  · intro j hj i hi
    exact edges p (sub i) (sub j) (fun x _ y _ => nn i j x y)
      (pair j (hj.trans_le cut) i (.inr ⟨hi,hj⟩))
  · intro i hi x hx j hj hL hij
    change p.E (fun z => ind (x ∈ V z i ∧ overload N V (w.mean F t) t x j z)) ≤ _
    rw [law _ (fun a b h _ => by unfold overload; rw [h i hi,h j hj])]
    exact joint i hi x hx j hj hL hij

#print axioms of_integrals

end
end GN53.Full.Project
