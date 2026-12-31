import FreqAll
namespace GN53.Full.Freq
noncomputable section
open Finset

def costs (M : ℕ) : Set ℝ := cost M '' Set.Ioc 0 1
def best (M : ℕ) := sInf (costs M)
variable {M : ℕ}
lemma has_cost (M : ℕ) : (costs M).Nonempty := ⟨cost M 1,1,⟨zero_lt_one,le_rfl⟩,rfl⟩

lemma best_ge (hM : 0 < M) : 1 ≤ best M := by
  apply le_csInf (has_cost M)
  rintro _ ⟨ε,hε,rfl⟩
  exact cost_ge hM hε.1

lemma best_le (hM : 0 < M) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) :
    best M ≤ cost M ε := by
  apply csInf_le _ (show cost M ε ∈ costs M from ⟨ε,⟨he,hu⟩,rfl⟩)
  refine ⟨1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact cost_ge hM hx.1

theorem best_bound (hM : 0 < M) : Bound M (best M) := by
  intro s hs hm
  by_cases h : s.Nonempty
  · have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr h
    rw [mul_comm,← div_le_iff₀ hp]
    apply le_csInf (has_cost M)
    rintro _ ⟨ε,hε,rfl⟩
    rw [div_le_iff₀ hp,mul_comm (cost M ε)]
    exact elementary hM hε.1 hε.2 s hs hm
  · simp [not_nonempty_iff_eq_empty.mp h]

theorem best_moment (hM : 0 < M) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1)
    (N h : ℕ) : Cond.Moment Torus.unit (arcI u v) (v-u)
      (covBudget N M h (v-u) (best M)) N h :=
  moment (best_bound hM) (zero_le_one.trans (best_ge hM)) (sub_nonneg.mpr huv) hM
    (arc_pair hu huv hv) N h

#print axioms best_moment
#print axioms best_le
end
end GN53.Full.Freq
