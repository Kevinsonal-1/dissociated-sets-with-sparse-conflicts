import SieveJoint
namespace GN53.Full.Sieve
noncomputable section
open MeasureTheory Project Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L : ℕ} {s : Slopes} {e h : ℝ}

lemma measurable_failure (B t : ℕ) (e : ℝ) (U : Finset ℝ) :
    MeasurableSet {w | ¬ regular B t e (draw w) U} := by
  have hc (i : ℕ) : Measurable (fun w => ((raw B (draw w) U i).card:ℝ)) := by
    let test (x : ℝ) (w : ℝ × ℝ) :=
      |(a (draw w) x:ℝ)-(draw w).u*x| ≤ radius B i ∧
      |(b (draw w) x:ℝ)-(draw w).v*x| ≤ radius B i
    have eq : (fun w => ((raw B (draw w) U i).card:ℝ)) =
        fun w => ∑ x ∈ U, ind (test x w) := by
      funext w
      have hsum := sum_filter (s := U) (p := fun x => test x w) (f := fun _ => (1:ℝ))
      simp only [sum_const,nsmul_eq_mul,mul_one] at hsum
      refine Eq.trans ?_ (Eq.trans hsum ?_)
      · congr 2
      · refine sum_congr rfl fun x _ => ?_
        by_cases h : test x w <;> simp [ind,h]
    rw [eq]
    refine Finset.measurable_fun_sum _ fun x _ => ?_
    have mt : MeasurableSet {w | test x w} := by
      have ha : Measurable (fun w => |(a (draw w) x:ℝ)-(draw w).u*x|) := by
        simp only [a,draw,slope,rounded]
        fun_prop
      have hb : Measurable (fun w => |(b (draw w) x:ℝ)-(draw w).v*x|) := by
        simp only [b,draw,slope,rounded]
        fun_prop
      exact (measurableSet_le ha measurable_const).inter (measurableSet_le hb measurable_const)
    exact Measurable.ite mt measurable_const measurable_const
  change MeasurableSet {w | regular B t e (draw w) U}ᶜ
  apply MeasurableSet.compl
  unfold regular
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le ((hc i).sub measurable_const).abs measurable_const

def plan (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ins : Instance Q N D) (sub : R ⊆ Q) (ht : 4 ≤ t) (hr : Room t D R.card)
    (hb : 1 ≤ B) (hm : 10 ≤ R.card)
    (q : ℝ) (M : ℕ) (A : ℝ) (cut : L ≤ t) (hq : 0 ≤ q) (hM : 0 < M)
    (hA : 0 ≤ A) (bound : Freq.Bound M A)
    (tail : ∀ j < t, L ≤ j →
      Freq.covBudget R.card M (Cond.cap t) (width B t (eps B F) j) A ≤
        q * (τ t * (marks B t e s R N).mean F t j / 2)^2)
    (small : let w := marks B t e s R N
             budget (w.mean F t)
               (fun i => pairs (Torus.err w t (eps B F) i i) (w.pool i) (w.pool i))
               (costs w F t N (Torus.err w t (eps B F))) L t q < 7/8) :
    Plan N F t (marks B t e s R N) :=
  ⟨L,q,M,A,cut,hq,hM,hA,bound,geom ins sub hm,
    fun _ hi => mass ok num ht hb hm hi,
    fun _ _ _ hx _ hj hL _ => room ok num ins sub ht hr hb hx hj hL,
    tail,small⟩

#print axioms measurable_failure
#print axioms plan
end
end GN53.Full.Sieve
