import SieveUniform
import SieveSelect
namespace GN53.Full.Sieve
noncomputable section
open MeasureTheory Project Finset
open scoped Classical
set_option maxHeartbeats 2000000

def prob (A : ℝ × ℝ → Prop) := Torus.square.real {w | A w}

theorem simultaneous {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D : ℕ} {e h c : ℝ}
    (ins : Instance Q N D) (sub : R ⊆ Q) (hm : 10 ≤ R.card) (ht : 4 ≤ t)
    (hh : 0 < h) (P : ℝ × ℝ → Prop) (mp : MeasurableSet {w | ¬ P w})
    (mc : ∀ U ⊆ R, MeasurableSet {w | ¬ regular B t e (draw w) U})
    (conc : ∀ U ⊆ R, prob (fun w => ¬ regular B t e (draw w) U) ≤ c)
    (small : c + R.card*c/h + R.card*(64/((t^12:ℕ):ℝ))/h + prob (fun w => ¬ P w) < 1) :
    ∃ w, Success B t e h (draw w) R N ∧ P w := by
  obtain ⟨X,hX,hb⟩ := band ins sub hm
  let K := ⌊2*X⌋₊+1
  let I := ↥(R.powerset) ⊕ (↥R × Fin K × Fin K) ⊕ Unit
  let ev : I → ℝ × ℝ → Prop := Sum.elim
    (fun U w => ¬ regular B t e (draw w) U.val)
    (Sum.elim (fun y w => w ∈ pairEvent y.1.val y.2.1.val y.2.2.val) (fun _ w => ¬ P w))
  have mev : ∀ i, MeasurableSet {w | ev i w} := by
    rintro (U|y|_)
    · exact mc U.val (mem_powerset.mp U.property)
    · exact measurable_pair _ _ _
    · exact mp
  obtain ⟨p,hp⟩ := finite_law Torus.square ev mev
  have prob_eq (i : I) : p.E (fun w => ind (ev i w)) = prob (ev i) := by
    rw [hp _ (fun w z he => by simp only [he i])]
    have eq : (fun w => ind (ev i w)) = Set.indicator {w | ev i w} (fun _ => (1:ℝ)) := by
      ext w
      simp [Set.indicator,ind]
    rw [eq,integral_indicator (mev i)]
    simp [prob]
  refine select p draw P (c := c) (g := 64/((t^12:ℕ):ℝ)) hh ?_ ?_ ?_
  · intro U hu
    exact (prob_eq (.inl ⟨U,mem_powerset.mpr hu⟩)).le.trans (conc U hu)
  · intro x hx
    have hx8 := hX.trans (hb x hx).1
    apply gcd_tail p draw hx8 (pow_pos (by omega : 0 < t) 12)
    intro i j
    by_cases ex : ∃ w, a (draw w) x = i ∧ b (draw w) x = j
    · obtain ⟨w,rfl,rfl⟩ := ex
      have encode (n : ℤ) (hn : 0 < n ∧ (n:ℝ) ≤ x) : ∃ k : Fin K, (k.val:ℤ) = n := by
        have hc : (n.toNat:ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg hn.1.le
        have hl : n.toNat ≤ ⌊2*X⌋₊ := Nat.le_floor (by rw [hc]; exact hn.2.trans (hb x hx).2)
        exact ⟨⟨n.toNat,Nat.lt_succ_of_le hl⟩,Int.toNat_of_nonneg hn.1.le⟩
      obtain ⟨i,hi⟩ := encode (a (draw w) x) (rounded_range (draw w).hu hx8)
      obtain ⟨j,hj⟩ := encode (b (draw w) x) (rounded_range (draw w).hv hx8)
      rw [← hi,← hj]
      exact (prob_eq (.inr (.inl (⟨x,hx⟩,i,j)))).le.trans
        (uniform_atom (by linarith : 0 < x) i.val j.val)
    · have eq : (fun w => ind (a (draw w) x = i ∧ b (draw w) x = j)) = fun _ => (0:ℝ) := by
        funext w
        simp only [ind,ite_eq_right (show ¬ (a (draw w) x = i ∧ b (draw w) x = j) from
          fun h => ex ⟨w,h⟩)]
      rw [eq,p.const]
      positivity
  · have ep : p.E (fun w => ind (¬ P w)) = prob (fun w => ¬ P w) :=
      prob_eq (.inr (.inr ()))
    rw [ep]
    exact small

#print axioms simultaneous
end
end GN53.Full.Sieve
