import Extract
import Margin
open Finset
namespace GN53.Full
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

/-- N stores closed neighbourhoods in Q. -/
structure Instance (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ) : Prop where
  band : ∃ X : ℝ, 2 ≤ X ∧ ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X
  dist : spaced Q
  cap : ∀ x ∈ Q, (N x).card ≤ D+1
  inside : ∀ x ∈ Q, N x ⊆ Q
  self : ∀ x ∈ Q, x ∈ N x
  sym : ∀ x ∈ Q, ∀ y ∈ Q, x ∈ N y → y ∈ N x

def Free (N : ℝ → Finset ℝ) (s : Finset ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, y ∈ N x → y = x

def Goal (Q : Finset ℝ) (N : ℝ → Finset ℝ) (B d : ℕ) :=
  ∃ s ⊆ Q, s.card = d ∧ Free N s ∧ Sep B s

def Binary (Q : Finset ℝ) (N : ℝ → Finset ℝ) (B d : ℕ) :=
  ∃ s ⊆ Q, s.card = d ∧ Free N s ∧ pairsOK B s

theorem hereditary {s t : Finset ℝ} {B : ℕ} (hs : Sep B s) (ht : t ⊆ s) : Sep B t := by
  intro c hc hn
  let f := fun x => if x ∈ t then c x else (0:ℤ)
  have h : ∀ x ∈ s, |f x| ≤ (B:ℤ) := by
    intro x _
    by_cases hx : x ∈ t
    · simpa [f,hx] using hc x hx
    · simp [f,hx]
  obtain ⟨y,hy,hn⟩ := hn
  have a := hs f h ⟨y,ht hy,by simpa [f,hy] using hn⟩
  have eq : ∑ x ∈ t, (c x:ℝ)*x = ∑ x ∈ s, (f x:ℝ)*x := by
    refine Eq.trans ?_ (sum_subset ht (f := fun x => (f x:ℝ)*x) ?_)
    · exact sum_congr rfl fun x hx => by simp [f,hx]
    · intro x _ hx; simp [f,hx]
  rwa [eq]

theorem necessity {Q N B d} (h : Goal Q N B d) : Binary Q N B d := by
  obtain ⟨s,hs,hd,hf,hp⟩ := h
  exact ⟨s,hs,hd,hf,fun _ hx _ hy => hereditary hp (insert_subset hx
    (singleton_subset_iff.mpr hy))⟩

/-- Extension is required only for a bounded, jointly valid prescribed set.
    Its two lower bounds are imposed on the remaining pool. -/
def Expansion (B : ℕ) := ∀ F : ℕ, ∃ K t₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ), Instance Q N D →
    ∀ E ⊆ Q, E.card ≤ F → Free N E → Sep B E →
    ∀ t ≥ t₀, K*(B+1)^t ≤ (Q \ cover N E).card →
    Room t D (Q \ cover N E).card →
      ∃ s ⊆ Q, E ⊆ s ∧ s.card = t+E.card ∧ Free N s ∧ Sep B s

def Reduction (B C : ℕ) := ∃ K d₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*(B+1)^d ≤ Q.card →
    d^2*((d-1)*D) ≤ d^2*Q.card + C*D →
    (Goal Q N B d ↔ Binary Q N B d)

theorem reduce {B : ℕ} (hB : 1 ≤ B) (C : ℕ) (ext : Expansion B) : Reduction B C := by
  let k := 4*(C+5)
  obtain ⟨K,t₀,hK,hext⟩ := ext (2*k)
  refine ⟨2*K,16+8*k+t₀+2*toll B (2*k)*k,by omega,?_⟩
  intro Q N D d ins hd hm low
  refine ⟨necessity,?_⟩
  rintro ⟨s,hsub,hs,hfree,hpair⟩
  specialize hext Q N D ins
  by_cases room : Room d D Q.card
  · have hem : Sep B ∅ := by simp [Sep]
    obtain ⟨z,hz,_,hc,hf,hp⟩ := hext ∅ (empty_subset _) (by simp)
      (by simp [Free]) hem d (by omega) (by simp [cover]; rw [mul_assoc] at hm; omega) (by simpa [cover] using room)
    exact ⟨z,hz,by simpa using hc,hf,hp⟩
  have hsize : d^4 ≤ Q.card := by
    have hb : 2 ≤ B+1 := by omega
    exact (exp4 d (by omega)).trans ((Nat.pow_le_pow_left hb d).trans
      ((Nat.le_mul_of_pos_left _ (show 0 < 2*K by omega)).trans hm))
  have cap := fun x hx => ins.cap x (hsub hx)
  have cv : ∀ E ⊆ Q, cover N E ⊆ Q := by
    intro E hE x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    exact ins.inside y (hE hy) hxy
  have hg : d*(D+1) ≤ Q.card + gain N (D+1) s := by
    have := card_le_card (cv s hsub)
    unfold gain; rw [hs];omega
  have big := enough (k:=k) (h:=toll B (2*k)) (by omega) (by omega) room hg
  have sp : spaced s := fun x hx y hy => ins.dist x (hsub hx) y (hsub hy)
  obtain ⟨E,hE,hle,sep,hgain⟩ := extract N s B (D+1) k D (4*d^2)
    sp hpair cap (by unfold k; omega) (by rw [hs]; exact big)
  have hq := Subset.trans hE hsub
  have eq : (Q \ cover N E).card + E.card*(D+1) =
      Q.card + gain N (D+1) E := by
    have he := cv E hq
    rw [card_sdiff_of_subset he]
    have := card_le_card he
    have := cover_bound N (D+1) E (fun x hx => cap x (hE hx))
    unfold gain; omega
  have hlow : (d-2)*D ≤ Q.card := by
    apply le_of_mul_le_mul_left _ (show 0 < d^2 from pow_pos (by omega) _)
    have hC : C ≤ d^2 := by
      have hd' : C ≤ d := by unfold k at hd; omega
      exact hd'.trans (Nat.le_self_pow (by decide) _)
    have h1 : d^2*((d-1)*D) = d^2*((d-2)*D) + d^2*D := by
      rw [← mul_add,← Nat.succ_mul,Nat.succ_eq_add_one,show d-2+1=d-1 by omega]
    rw [h1] at low
    exact Nat.le_of_add_le_add_right (low.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right D hC) _))
  obtain ⟨cost,hhalf⟩ := expenses (by omega) hsize (by omega) room hlow eq
  have hr := residual low hgain cost (by omega) eq
  have hex : K*(B+1)^(d-E.card) ≤ (Q \ cover N E).card := by
    have hv := Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega : 0 < B+1)
      (Nat.sub_le d E.card))
    rw [mul_assoc] at hm
    omega
  obtain ⟨z,hz,_,hc,hf,hp⟩ := hext E hq hle (fun x hx y hy => hfree x (hE hx) y (hE hy))
    sep _ (by omega) hex hr
  exact ⟨z,hz,by omega,hf,hp⟩

#print axioms reduce
end
end GN53.Full
