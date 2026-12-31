import Mathlib

section AuditBenefit

open Finset
namespace GN53.Full
noncomputable section
variable {α : Type*} [DecidableEq α] (N : α → Finset α) (c : ℕ)
def cover (s : Finset α) := s.biUnion N
def gain (s : Finset α) := s.card * c - (cover N s).card

lemma cover_bound (s : Finset α) (h : ∀ x ∈ s, (N x).card ≤ c) :
    (cover N s).card ≤ s.card * c := by
  unfold cover
  exact card_biUnion_le.trans ((sum_le_sum h).trans (by simp))

lemma gain_add {s t : Finset α} (hd : Disjoint s t)
    (hs : ∀ x ∈ s, (N x).card ≤ c) (ht : ∀ x ∈ t, (N x).card ≤ c) :
    gain N c s + gain N c t ≤ gain N c (s ∪ t) := by
  have h₁ := cover_bound N c s hs
  have h₂ := cover_bound N c t ht
  unfold gain cover at *
  rw [card_union_of_disjoint hd,add_mul,union_biUnion]
  have := card_union_le (s.biUnion N) (t.biUnion N)
  omega

lemma insert_biUnion (x : α) (s : Finset α) (f : α → Finset α) :
    (insert x s).biUnion f = f x ∪ s.biUnion f := by
  ext y
  simp

lemma pair_inter {x y : α} (h : x ≠ y) (hx : (N x).card ≤ c) (hy : (N y).card ≤ c) :
    (N x ∩ N y).card ≤ gain N c {x,y} := by
  have := card_union_add_card_inter (N x) (N y)
  simp only [gain,cover,card_pair h,insert_biUnion,singleton_biUnion]
  omega

theorem gain_pairs (s : Finset α) (h : ∀ x ∈ s, (N x).card ≤ c) :
    gain N c s ≤ ∑ x ∈ s, ∑ y ∈ s, gain N c {x,y} := by
  induction s using Finset.induction_on with
  | empty => simp [gain,cover]
  | @insert x s hx ih =>
    have hs : ∀ y ∈ s, (N y).card ≤ c := fun y hy => h y (mem_insert_of_mem hy)
    have hc := h x (mem_insert_self _ _)
    have hcov : (N x ∩ cover N s).card ≤ ∑ y ∈ s, gain N c {x,y} := by
      unfold cover
      rw [inter_biUnion]
      exact card_biUnion_le.trans (sum_le_sum fun y hy =>
        pair_inter N c (fun he => hx (he.symm ▸ hy)) hc (hs y hy))
    have step : gain N c (insert x s) ≤ gain N c {x,x} +
        (∑ y ∈ s, gain N c {x,y}) + gain N c s := by
      have ht := card_union_add_card_inter (N x) (cover N s)
      unfold gain at hcov ⊢
      rw [card_insert_of_notMem hx, add_mul, one_mul,show cover N (insert x s) =
        N x ∪ cover N s from insert_biUnion _ _ _]
      simp only [insert_eq_of_mem (mem_singleton_self x),card_singleton,one_mul,
        show cover N {x} = N x by simp [cover]]
      omega
    rw [sum_insert hx,sum_insert hx]
    exact step.trans (Nat.add_le_add_left ((ih hs).trans (sum_le_sum fun _ _ =>
      sum_le_sum_of_subset (subset_insert _ _))) _)

#print axioms gain_pairs
end
end GN53.Full

end AuditBenefit

section AuditAvoid

open Finset
namespace GN53.Full
noncomputable section
open scoped Classical
def Sep (B : ℕ) (E : Finset ℝ) : Prop :=
  ∀ c : ℝ → ℤ, (∀ x ∈ E, |c x| ≤ (B : ℤ)) → (∃ x ∈ E, c x ≠ 0) →
    1 ≤ |∑ x ∈ E, (c x : ℝ)*x|

def spaced (Q : Finset ℝ) := ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → 1 ≤ |x-y|

lemma near_card {Q : Finset ℝ} (hq : spaced Q) (s : ℝ) {a : ℤ} (ha : a ≠ 0) :
    (Q.filter fun x => |(a : ℝ)*x + s| < 1).card ≤ 2 := by
  let T := Q.filter fun x => |(a : ℝ)*x+s| < 1
  let f := fun x : ℝ => decide (0 ≤ (a:ℝ)*x+s)
  have hi : Set.InjOn f T := by
    intro x hx y hy he
    obtain ⟨hxq,hx'⟩ := mem_filter.mp hx
    obtain ⟨hyq,hy'⟩ := mem_filter.mp hy
    by_contra h
    have hz : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |a| by have := abs_pos.mpr ha; omega)
    have hl := one_le_mul_of_one_le_of_one_le hz (hq x hxq y hyq h)
    rw [← abs_mul,mul_sub] at hl
    have hs : (0 ≤ (a:ℝ)*x+s) ↔ (0 ≤ (a:ℝ)*y+s) := by simpa [f] using he
    have := abs_lt.mp hx'
    have hyh := abs_lt.mp hy'
    apply (not_lt.mpr hl)
    rw [abs_lt]
    by_cases hv : 0 ≤ (a:ℝ)*x+s
    · have := hs.mp hv; constructor <;> linarith
    · have := mt hs.mpr hv; constructor <;> linarith
  have ht := card_le_univ (T.image f)
  rw [card_image_of_injOn hi] at ht
  simpa using ht

lemma offsets (B : ℕ) (E : Finset ℝ) :
    ∃ P : Finset ℝ, P.card ≤ (2*B+1)^E.card ∧
      ∀ c : ℝ → ℤ, (∀ x ∈ E, |c x| ≤ (B:ℤ)) → ∑ x ∈ E, (c x:ℝ)*x ∈ P := by
  induction E using Finset.induction_on with
  | empty => exact ⟨{0},by simp,by simp⟩
  | @insert x E hx ih =>
    obtain ⟨P,hp,hs⟩ := ih
    let Z := Icc (-(B:ℤ)) (B:ℤ)
    have hz : Z.card = 2*B+1 := by unfold Z; rw [Int.card_Icc]; omega
    refine ⟨(P ×ˢ Z).image (fun t => (t.2:ℝ)*x+t.1),card_image_le.trans ?_,?_⟩
    · rw [card_product,hz,card_insert_of_notMem hx,pow_succ]
      exact Nat.mul_le_mul_right _ hp
    · intro c hc
      rw [sum_insert hx]
      refine mem_image.mpr ⟨(∑ y ∈ E,(c y:ℝ)*y,c x),mem_product.mpr ⟨hs c
        (fun y hy => hc y (mem_insert_of_mem hy)),?_⟩,rfl⟩
      exact mem_Icc.mpr (abs_le.mp (hc x (mem_insert_self _ _)))

def toll (B f : ℕ) := f + (2*B+1)^f * (2*B+1) * 2

theorem avoid {Q E : Finset ℝ} {B f : ℕ} (hq : spaced Q) (he : Sep B E)
    (hf : E.card ≤ f) :
    ∃ bad : Finset ℝ, bad.card ≤ toll B f ∧
      ∀ x ∈ Q, x ∉ bad → x ∉ E ∧ Sep B (insert x E) := by
  obtain ⟨P,hp,hs⟩ := offsets B E
  let Z := (Icc (-(B:ℤ)) (B:ℤ)).erase 0
  let W := P ×ˢ Z
  let T := fun t : ℝ × ℤ => Q.filter fun x => |(t.2:ℝ)*x+t.1| < 1
  have hw : W.card ≤ (2*B+1)^f * (2*B+1) := by
    unfold W
    rw [card_product]
    refine Nat.mul_le_mul (hp.trans (Nat.pow_le_pow_right (by omega) hf)) ?_
    unfold Z
    exact (card_erase_le).trans (by rw [Int.card_Icc]; omega)
  refine ⟨E ∪ W.biUnion T, (card_union_le _ _).trans (Nat.add_le_add hf ?_),?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 2) ?_).trans ?_)
    · intro t ht
      exact near_card hq t.1 (mem_erase.mp (mem_product.mp ht).2).1
    · simpa using Nat.mul_le_mul_right 2 hw
  intro x hx hbad
  simp only [mem_union,not_or] at hbad
  refine ⟨hbad.1,?_⟩
  intro c hc hn
  have hc' := fun y hy => hc y (mem_insert_of_mem hy : y ∈ insert x E)
  rw [sum_insert hbad.1]
  by_cases hz : c x = 0
  · simp only [hz,Int.cast_zero,zero_mul,zero_add]
    apply he c hc'
    obtain ⟨y,hy,hn⟩ := hn
    exact ⟨y,(mem_insert.mp hy).resolve_left (fun h => hn (h ▸ hz)),hn⟩
  by_contra! h
  apply hbad.2
  exact mem_biUnion.mpr ⟨(∑ y ∈ E,(c y:ℝ)*y,c x),mem_product.mpr
    ⟨hs c hc',mem_erase.mpr ⟨hz,mem_Icc.mpr (abs_le.mp (hc x (mem_insert_self _ _)))⟩⟩,
    mem_filter.mpr ⟨hx,h⟩⟩

#print axioms avoid
end
end GN53.Full

end AuditAvoid

section AuditRowBound

open Finset
namespace GN53.Full
variable {α : Type*} [DecidableEq α]

lemma capped_sum (s bad : Finset α) (w : α → ℕ) {h a b : ℕ} (hs : bad.card ≤ h)
    (hb : ∀ x ∈ s, w x ≤ b) (ha : ∀ x ∈ s, x ∉ bad → w x ≤ a) :
    ∑ x ∈ s, w x ≤ s.card * a + h*b := by
  have decomp : ∑ x ∈ s, w x = (∑ x ∈ s \ bad, w x) + ∑ x ∈ s ∩ bad, w x := by
    rw [← sum_union (by
      exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_inter.mp hy).2)]
    congr 1
    ext x
    simp
  rw [decomp]
  apply Nat.add_le_add
  · exact (sum_le_card_nsmul _ _ a (fun x hx => ha x (mem_sdiff.mp hx).1
        (mem_sdiff.mp hx).2)).trans (by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right a (card_le_card sdiff_subset))
  · exact (sum_le_card_nsmul _ _ b (fun x hx => hb x (mem_inter.mp hx).1)).trans (by
          rw [smul_eq_mul]
          exact Nat.mul_le_mul_right b ((card_le_card inter_subset_right).trans hs))

theorem grid_hit (s : Finset α) (w : α → α → ℕ) {h a b : ℕ}
    (hb : ∀ x ∈ s, ∀ y ∈ s, w x y ≤ b)
    (big : s.card*(s.card*a+h*b) + h*(s.card*b) < ∑ x ∈ s, ∑ y ∈ s, w x y)
    (bad : Finset α) (hc : bad.card ≤ h)
    (more : α → Finset α) (hm : ∀ x ∈ s, x ∉ bad → (more x).card ≤ h) :
    ∃ x ∈ s, x ∉ bad ∧ ∃ y ∈ s, y ∉ more x ∧ a < w x y := by
  by_contra! hn
  apply big.not_ge
  apply capped_sum s bad _ hc
  · intro x hx
    simpa using sum_le_card_nsmul s (w x) b (hb x hx)
  · intro x hx hn'
    exact capped_sum _ _ _ (hm x hx hn') (hb x hx) (hn x hx hn')

#print axioms grid_hit
end GN53.Full

end AuditRowBound

section AuditExtract



open Finset
namespace GN53.Full
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000

def pairsOK (B : ℕ) (s : Finset ℝ) := ∀ x ∈ s, ∀ y ∈ s, Sep B {x,y}

theorem extract (N : ℝ → Finset ℝ) (s : Finset ℝ) (B c k a L : ℕ)
    (sp : spaced s) (hp : pairsOK B s) (cap : ∀ x ∈ s, (N x).card ≤ c)
    (hk : 0 < k)
    (big : s.card*(s.card*a+toll B (2*k)*(k*a)) +
      toll B (2*k)*(s.card*(k*a)) < L * gain N c s) :
    ∃ E ⊆ s, E.card ≤ 2*k ∧ Sep B E ∧ k*a ≤ L * gain N c E := by
  by_cases hh : ∃ x ∈ s, ∃ y ∈ s, k*a ≤ L * gain N c {x,y}
  · obtain ⟨x,hx,y,hy,h⟩ := hh
    refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,hp x hx y hy,h⟩
    have := card_insert_le x ({y} : Finset ℝ)
    rw [card_singleton] at this
    omega
  push Not at hh
  let w := fun x y => L * gain N c {x,y}
  have ht : L * gain N c s ≤ ∑ x ∈ s, ∑ y ∈ s, w x y := by
    simpa only [mul_sum,w] using Nat.mul_le_mul_left L (gain_pairs N c s cap)
  have loop : ∀ j ≤ k, ∃ E ⊆ s, E.card ≤ 2*j ∧ Sep B E ∧ j*a ≤ L * gain N c E := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨∅,empty_subset _,by simp,by simp [Sep],by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨E,hE,hcard,hs,hg⟩ := ih (by omega)
      obtain ⟨bad,hbad,hgood⟩ := avoid sp hs (show E.card ≤ 2*k by omega)
      have more : ∀ x, ∃ t : Finset ℝ, t.card ≤ toll B (2*k) ∧
          (x ∈ s → x ∉ bad → ∀ y ∈ s, y ∉ t → y ∉ insert x E ∧
            Sep B (insert y (insert x E))) := by
        intro x
        by_cases hx : x ∈ s ∧ x ∉ bad
        · have hc := card_insert_le x E
          obtain ⟨t,ht',hz⟩ := avoid sp (hgood x hx.1 hx.2).2
            (show (insert x E).card ≤ 2*k by omega)
          exact ⟨t,ht',fun _ _ => hz⟩
        · exact ⟨∅,by simp,fun ha hb => (hx ⟨ha,hb⟩).elim⟩
      choose t htb htg using more
      obtain ⟨x,hx,hu,y,hy,hv,hw⟩ := grid_hit s w
        (fun x hx y hy => (hh x hx y hy).le) (big.trans_le ht) bad hbad t
        (fun x _ _ => htb x)
      obtain ⟨hn,hnew⟩ := htg x hx hu y hy hv
      have hxe := (hgood x hx hu).1
      have hye : y ∉ E := fun hy' => hn (mem_insert_of_mem hy')
      have hsub : ({x,y} : Finset ℝ) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
      have hadd := gain_add N c (show Disjoint E ({x,y} : Finset ℝ) by
        simp [disjoint_insert_right,hxe,hye])
        (fun z hz => cap z (hE hz)) (fun z hz => cap z (hsub hz))
      have eq : E ∪ {x,y} = insert y (insert x E) := by ext z; simp; tauto
      refine ⟨E ∪ {x,y},union_subset hE hsub,?_,eq.symm ▸ hnew,?_⟩
      · rw [eq]
        have := card_insert_le x E
        have := card_insert_le y (insert x E)
        omega
      · rw [Nat.succ_mul]
        exact (Nat.add_le_add hg hw.le).trans (by rw [← mul_add];exact Nat.mul_le_mul_left L hadd)
  exact loop k le_rfl
#print axioms extract
end
end GN53.Full

end AuditExtract

section AuditMargin

namespace GN53.Full
set_option maxHeartbeats 1200000
def Room (d D m : ℕ) := d^2 * ((d-1)*D) + D ≤ d^2*m

lemma narrow {d D m : ℕ} (hd : 2 ≤ d) (hn : ¬ Room d D m) :
    m < d*D := by
  by_contra! hh
  apply hn
  unfold Room
  have hid : (d-1)*D + D = d*D := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have h1 : 1 ≤ d^2 := by nlinarith
  calc
    _ ≤ d^2 * ((d-1)*D) + d^2 * D := Nat.add_le_add_left (Nat.le_mul_of_pos_left D h1) _
    _ = d^2 * (d*D) := by rw [← mul_add,hid]
    _ ≤ _ := Nat.mul_le_mul_left _ hh

lemma enough {d D m g k h : ℕ} (hd : 2 ≤ d) (ht : 2*h*k ≤ d)
    (hn : ¬ Room d D m) (hg : d*(D+1) ≤ m + g) :
    d*(d*D+h*(k*D)) + h*(d*(k*D)) < 4*d^2*g := by
  unfold Room at hn
  have he : d-1+1=d := by omega
  have hb : d^2*D < d^2*g + D := by
    have hi : d^2*(d*D) = d^2*((d-1)*D) + d^2*D := by
      rw [← mul_add,← Nat.succ_mul, Nat.succ_eq_add_one,he]
    have hm : d*D ≤ m+g := by nlinarith only [hg]
    nlinarith only [hi, Nat.mul_le_mul_left (d^2) hm,hn]
  have hd' : 2*D ≤ d^2*D := Nat.mul_le_mul_right D (by nlinarith)
  nlinarith only [Nat.mul_le_mul_right (d*D) ht, hb, hd']

lemma residual {d D m g e m' C : ℕ}
    (low : d^2*((d-1)*D) ≤ d^2*m + C*D)
    (gain : 4*(C+5)*D ≤ 4*d^2*g) (cost : d^2*e ≤ D)
    (half : 2*e+2 ≤ d) (eq : m' + e*(D+1) = m+g) :
    Room (d-e) D m' := by
  have he : d-e-1+e = d-1 := by omega
  have hd : d^2*((d-1)*D) = d^2*((d-e-1)*D) + d^2*(e*D) := by
    rw [← mul_add,← add_mul,he]
  have hx : d^2*((d-e-1)*D) + 4*D ≤ d^2*m' := by
    nlinarith only [low, gain, cost, hd, congrArg (fun x : ℕ => d^2*x) eq]
  have hh : d ≤ 2*(d-e) := by omega
  have ht : d^2 ≤ 4*(d-e)^2 := by nlinarith [Nat.pow_le_pow_left hh 2]
  apply le_of_mul_le_mul_left _ (show 0 < d^2 from pow_pos (by omega) _)
  nlinarith only [Nat.mul_le_mul_left ((d-e)^2) hx,Nat.mul_le_mul_right D ht]

lemma exp4 (d : ℕ) (hd : 16 ≤ d) : d^4 ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    rw [pow_succ 2 d]
    have hx : 16*(d+1) ≤ 17*d := by omega
    nlinarith only [Nat.pow_le_pow_left hx 4, ih, Nat.zero_le (d^4)]

lemma expenses {d m D e m' g : ℕ} (hd : 16 ≤ d)
    (hw : d^4 ≤ m) (he : 4*e ≤ d)
    (hn : ¬ Room d D m) (low : (d-2)*D ≤ m)
    (eq : m' + e*(D+1) = m+g) :
    d^2*e ≤ D ∧ m ≤ 2*m' := by
  have hh := narrow (by omega) hn
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < d by omega)
    nlinarith only [hw,hh,Nat.mul_le_mul_left (d^3) (show e ≤ d by omega)]
  · have hf : 2*e + 1 ≤ d-2 := by omega
    have hcost : 2*e ≤ D := by
      apply le_of_mul_le_mul_left _ (show 0 < d by omega)
      nlinarith only [hw,hh,Nat.mul_le_mul_left d (show 2*e ≤ d by omega),
        Nat.pow_le_pow_right (show 0 < d by omega) (show 2 ≤ 4 by decide)]
    nlinarith only [low,Nat.mul_le_mul_right D hf, hcost,eq,Nat.zero_le g]

#print axioms residual
end GN53.Full

end AuditMargin

section AuditReduction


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

end AuditReduction

section AuditPhase

namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1400000

lemma sum_bound {d B : ℕ} {c : ℕ → ℤ} {p u : ℕ → ℝ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ)) (hp : ∀ i < d, |p i| ≤ u i) :
    |∑ i ∈ range d, (c i:ℝ)*p i| ≤ B * ∑ i ∈ range d, u i := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  rw [abs_mul]
  exact mul_le_mul (by exact_mod_cast hc i (mem_range.mp hi)) (hp i (mem_range.mp hi))
    (abs_nonneg _) (by positivity)

lemma dominant {d B : ℕ} {c : ℕ → ℤ} {p u : ℕ → ℝ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ)) (hp : ∀ i < d, |p i| ≤ u i)
    (hd : ∀ i < d, B*(∑ j ∈ range i, u j) < p i)
    (hz : ∑ i ∈ range d, (c i:ℝ)*p i = 0) :
    ∀ i < d, c i = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ] at hz
    have hc' := fun i (hi : i < d) => hc i (by omega)
    have hp' := fun i (hi : i < d) => hp i (by omega)
    have hlast : c d = 0 := by
      by_contra h
      have ha : (1:ℝ) ≤ |(c d:ℝ)| := by
        exact_mod_cast (show (1:ℤ) ≤ |c d| by have := abs_pos.mpr h; omega)
      have hi := (sum_bound hc' hp').trans_lt (hd d (by omega))
      rw [eq_neg_of_add_eq_zero_left hz,abs_neg,abs_mul] at hi
      nlinarith [abs_nonneg (p d),le_abs_self (p d)]
    rw [hlast,Int.cast_zero,zero_mul,add_zero] at hz
    intro i hi
    by_cases e : i = d
    · rwa [e]
    exact ih hc' hp' (fun j hj => hd j (by omega)) hz i (by omega)

def dot (d : ℕ) (c w : ℕ → ℤ) : ℤ := ∑ i ∈ range d, c i * w i

lemma round_near {d B : ℕ} {c a : ℕ → ℤ} {x ρ : ℕ → ℝ} {u s : ℝ}
    (hc : ∀ i < d, |c i| ≤ (B:ℤ))
    (hu : |u| ≤ 1/4)
    (hr : B * (∑ i ∈ range d, ρ i) < (1:ℝ)/4)
    (ha : ∀ i < d, |(a i:ℝ) - u*x i| ≤ ρ i)
    (hs : |s+∑ i ∈ range d, (c i:ℝ)*x i| < 1) :
    |(dot d c a:ℝ)+u*s| < 1/2 := by
  have h1 := (sum_bound hc (p:=fun i => (a i:ℝ) - u*x i) ha).trans_lt hr
  have h2 : |u*(s+∑ i ∈ range d,(c i:ℝ)*x i)| ≤ 1/4 := by
    rw [abs_mul]
    exact (mul_le_mul hu hs.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have he : (dot d c a:ℝ)+u*s =
      (∑ i ∈ range d, (c i:ℝ)*((a i:ℝ)-u*x i)) + u*(s+∑ i ∈ range d,(c i:ℝ)*x i) := by
    unfold dot
    push_cast
    simp only [mul_add, mul_sub, sum_sub_distrib, mul_sum]
    simp_rw [show ∀ i, (c i:ℝ)*(u*x i) = u*((c i:ℝ)*x i) from fun _ => by ring,← mul_sum]
    ring
  rw [he]
  exact (abs_add_le _ _).trans_lt (by linarith only [h1,h2])

#print axioms dominant
#print axioms round_near
end
end GN53.Full

end AuditPhase

section AuditFrame


namespace GN53.Full
noncomputable section
open Finset
set_option maxHeartbeats 1800000

/-- Two rounded coordinates and a shared phase. All inequalities are pointwise.
The finite set P indexes signed sums on the prescribed points. -/
structure Frame (B d : ℕ) (P : Finset ℝ) (A : ℕ → Finset ℝ) where
  u : ℝ
  v : ℝ
  θ : ℝ
  ψ : ℝ
  η : ℝ
  ρ : ℕ → ℝ
  U : ℕ → ℝ
  a : ℝ → ℤ
  b : ℝ → ℤ
  z : ℝ → ℤ
  hu : |u| ≤ 1/4
  hv : |v| ≤ 1/4
  small : η ≤ 1
  errors : B * (∑ i ∈ range d, ρ i) < (1:ℝ)/4
  total : B * (∑ i ∈ range d, U i) < η
  ha : ∀ i < d, ∀ x ∈ A i, |(a x:ℝ)-u*x| ≤ ρ i
  hb : ∀ i < d, ∀ x ∈ A i, |(b x:ℝ)-v*x| ≤ ρ i
  hi : ∀ i < d, ∀ x ∈ A i, |θ*a x + ψ*b x + z x| ≤ U i
  lo : ∀ i < d, ∀ x ∈ A i, B * (∑ j ∈ range i, U j) < θ*a x + ψ*b x + z x
  avoid : ∀ s ∈ P, ∀ w w' : ℤ, |(w:ℝ)+u*s| < 1/2 → |(w':ℝ)+v*s| < 1/2 →
      (w ≠ 0 ∨ w' ≠ 0) → ∀ l : ℤ, η ≤ |θ*w+ψ*w'+l|

variable {B d : ℕ} {P : Finset ℝ} {A : ℕ → Finset ℝ}

lemma Frame.noCancel (f : Frame B d P A) {x : ℕ → ℝ} (hx : ∀ i < d, x i ∈ A i)
    {c : ℕ → ℤ} (hc : ∀ i < d, |c i| ≤ (B:ℤ)) {s : ℝ} (hs : s ∈ P)
    (h : |s+∑ i ∈ range d, (c i:ℝ)*x i| < 1) :
    ∀ i < d, c i = 0 := by
  let p := fun i => f.θ*f.a (x i) + f.ψ*f.b (x i) + f.z (x i)
  let w := dot d c (f.a ∘ x)
  let w' := dot d c (f.b ∘ x)
  let l := dot d c (f.z ∘ x)
  have high : ∀ i < d, |p i| ≤ f.U i := fun i hi => f.hi i hi _ (hx i hi)
  have eq : ∑ i ∈ range d, (c i:ℝ)*p i = f.θ*w + f.ψ*w' + l := by
    unfold w w' l dot p
    push_cast
    simp only [Function.comp_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have ht := (sum_bound hc high).trans_lt f.total
  rw [eq] at ht
  have hu : |(w:ℝ)+f.u*s| < 1/2 :=
    round_near hc f.hu f.errors (a:=f.a ∘ x) (fun i hi => f.ha i hi _ (hx i hi)) h
  have hv : |(w':ℝ)+f.v*s| < 1/2 :=
    round_near hc f.hv f.errors (a:=f.b ∘ x) (fun i hi => f.hb i hi _ (hx i hi)) h
  have hn : ¬ (w ≠ 0 ∨ w' ≠ 0) := fun hh => ht.not_ge (f.avoid s hs w w' hu hv hh l)
  push Not at hn
  rw [hn.1,hn.2] at ht eq
  simp only [Int.cast_zero,mul_zero,zero_add] at ht eq
  have hl : |l| < (1:ℤ) := by exact_mod_cast ht.trans_le f.small
  have hl' : l=0 := by have := abs_lt.mp hl;omega
  rw [hl',Int.cast_zero] at eq
  exact dominant hc high (fun i hi => f.lo i hi _ (hx i hi)) eq

lemma Frame.inj (f : Frame B d P A) (hB : 1 ≤ B)
    {x : ℕ → ℝ} (hx : ∀ i < d, x i ∈ A i) :
    Set.InjOn x (range d) := by
  have hlt (i j : ℕ) (hi : i < j) (hj : j < d) : x i ≠ x j := by
    have hpos : ∀ k < d, 0 ≤ f.U k := fun k hk =>
      (abs_nonneg _).trans (f.hi k hk _ (hx k hk))
    have h1 : f.U i ≤ ∑ k ∈ range j, f.U k := single_le_sum
      (fun k hk => hpos k (lt_trans (mem_range.mp hk) hj)) (mem_range.mpr hi)
    have hi' := lt_trans hi hj
    have h2 := le_trans (le_abs_self _) (f.hi i hi' _ (hx i hi'))
    have h3 := f.lo j hj _ (hx j hj)
    have h4 : (1:ℝ) ≤ B := by exact_mod_cast hB
    intro he
    rw [he] at h2
    nlinarith [hpos i hi']
  intro i hi j hj e
  rcases lt_trichotomy i j with h|h|h
  · exact (hlt i j h (mem_range.mp hj) e).elim
  · exact h
  · exact (hlt j i h (mem_range.mp hi) e.symm).elim

#print axioms Frame.noCancel
#print axioms Frame.inj
end
end GN53.Full

end AuditFrame

section AuditChooser

/- GN53 V5. Real-valued vertices, derived from our archived Resolve and SharpGreedy
   at Kevinsonal-1/goldbach-gn54-gn55-partial-results e7afb46548467c54c4d76ceb9de621893c97b468.
   Only the slot index remains natural. -/
/- Selecting an independent transversal by fixing one coordinate at a time.
   Ambient pools may overlap. Conflicts on the diagonal are ignored here.
   In the final application, distinctness follows from the gap criterion. -/
namespace GN53.Full.Pick
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

variable (C : ℝ → ℝ → Prop)
def edge (x y : ℝ) : ℝ := if x ≠ y ∧ (C x y ∨ C y x) then 1 else 0
def count (U V : Finset ℝ) : ℝ := ∑ x ∈ U, ∑ y ∈ V, edge C x y
def density (U V : Finset ℝ) : ℝ := count C U V / (U.card * (V.card:ℝ))
def energy (A : ℕ → Finset ℝ) (d : ℕ) : ℝ :=
  ∑ j ∈ range d, ∑ i ∈ range j, density C (A i) (A j)

lemma edge_nonneg (x y : ℝ) : 0 ≤ edge C x y := by unfold edge; split <;> norm_num
lemma count_nonneg (U V : Finset ℝ) : 0 ≤ count C U V :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => edge_nonneg C _ _
lemma density_nonneg (U V : Finset ℝ) : 0 ≤ density C U V :=
  div_nonneg (count_nonneg C _ _) (by positivity)

lemma average_left (U V : Finset ℝ) (hu : 0 < U.card) :
    ∑ x ∈ U, density C {x} V = U.card * density C U V := by
  have h : (U.card:ℝ) ≠ 0 := by positivity
  simp only [density,count,sum_singleton,card_singleton,Nat.cast_one,one_mul,← sum_div]
  rw [← div_div, mul_div_assoc',mul_div_cancel₀ _ h]

lemma density_symm (U V : Finset ℝ) : density C U V = density C V U := by
  unfold density count
  rw [sum_comm,mul_comm (U.card:ℝ)]
  refine congrArg (fun t : ℝ => t / _) (sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_)
  unfold edge
  split_ifs <;> first | rfl | tauto

lemma average_pair (A : ℕ → Finset ℝ) (i j t : ℕ) (hij : i < j)
    (ht : 0 < (A t).card) :
    ∑ x ∈ A t, density C (Function.update A t {x} i) (Function.update A t {x} j) =
      (A t).card * density C (A i) (A j) := by
  by_cases hi : i = t
  · subst t
    simp_rw [Function.update_self,Function.update_of_ne hij.ne']
    exact average_left C _ _ ht
  by_cases hj : j = t
  · subst t
    simp_rw [Function.update_self,Function.update_of_ne hij.ne]
    rw [density_symm C (A i) (A j)]
    simp_rw [density_symm C (A i) _]
    exact average_left C _ _ ht
  simp [Function.update_of_ne hi,Function.update_of_ne hj]

lemma improve (A : ℕ → Finset ℝ) {t : ℕ} (ht : 0 < (A t).card) (d : ℕ) :
    ∃ x ∈ A t, energy C (Function.update A t {x}) d ≤ energy C A d := by
  have he : ∑ x ∈ A t, energy C (Function.update A t {x}) d =
      (A t).card * energy C A d := by
    unfold energy
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i hi => average_pair C A i j t (mem_range.mp hi) ht
  by_contra! hn
  have hh := sum_lt_sum_of_nonempty (card_pos.mp ht) hn
  rw [he,sum_const,nsmul_eq_mul] at hh
  exact (lt_irrefl _ hh)

lemma resolve_aux (A : ℕ → Finset ℝ) (d : ℕ) (ha : ∀ i < d, 0 < (A i).card)
    (t : ℕ) (ht : t ≤ d) :
    ∃ V : ℕ → Finset ℝ, energy C V d ≤ energy C A d ∧
      (∀ i < t, ∃ x ∈ A i, V i = {x}) ∧ ∀ i ≥ t, V i = A i := by
  induction t with
  | zero => exact ⟨A,le_rfl,by simp,by simp⟩
  | succ t ih =>
    obtain ⟨V,he,hf,hg⟩ := ih (by omega)
    obtain ⟨x,hx,hx'⟩ := improve C V (t:=t) (by rw [hg t le_rfl]; exact ha t ht) d
    refine ⟨Function.update V t {x},hx'.trans he,?_,?_⟩
    · intro i hi
      by_cases hit : i = t
      · subst i
        rw [hg t le_rfl] at hx
        exact ⟨x,hx,Function.update_self _ _ _⟩
      rw [Function.update_of_ne hit]
      exact hf i (by omega)
    · intro i hi
      rw [Function.update_of_ne (show i ≠ t by omega)]
      exact hg i (by omega)

theorem resolve (A : ℕ → Finset ℝ) (d : ℕ) (ha : ∀ i < d, 0 < (A i).card)
    (h : energy C A d < 1) :
    ∃ x : ℕ → ℝ, (∀ i < d, x i ∈ A i) ∧ ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  obtain ⟨V,he,hf,_⟩ := resolve_aux C A d ha d le_rfl
  choose! x hx hv using hf
  have hs (i j : ℕ) (hij : i < j) (hj : j < d) : edge C (x i) (x j) < 1 := by
    have ht := single_le_sum (f:=fun k => ∑ l ∈ range k, density C (V l) (V k))
      (fun _ _ => sum_nonneg (fun _ _ => density_nonneg C _ _)) (mem_range.mpr hj)
    have hu := single_le_sum (f:=fun l => density C (V l) (V j))
      (fun _ _ => density_nonneg C _ _) (mem_range.mpr hij)
    have hw := (hu.trans ht).trans_lt (he.trans_lt h)
    simpa [hv i (by omega),hv j hj,density,count] using hw
  refine ⟨x,hx,?_⟩
  intro i hi j hj hn hd hc
  rcases hn.lt_or_gt with hij|hji
  · simpa [edge,hd,hc] using hs i j hij hj
  · simpa [edge,hd.symm,hc] using hs j i hji hi

#print axioms resolve
end
end GN53.Full.Pick

/- Adapted from knapsack-quad/Greedy.lean with a variable edge budget. Low slots are resolved with GN53.Full.Pick.resolve.
   High slots are filled in order after discarding vertices with excessive
   forward degree. This deterministic step does not assume independence. -/
namespace GN53.Full.Pick.Sharp
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable (rate : ℝ) (C : ℝ → ℝ → Prop) (A : ℕ → Finset ℝ) (μ : ℕ → ℝ) {L d : ℕ}

def viable (rate : ℝ) (C : ℝ → ℝ → Prop) (A : ℕ → Finset ℝ) (μ : ℕ → ℝ)
    (L d i : ℕ) : Finset ℝ :=
  (A i).filter fun x => ∀ j < d, L ≤ j → i < j →
    (∑ y ∈ A j, edge C x y) ≤ rate * μ j

lemma low_energy (hL : L ≤ d) (hm : ∀ i < d, 0 < μ i)
    (hn : ∀ i < d, μ i / 4 < (viable rate C A μ L d i).card)
    (he : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * count C (A i) (A j) / (μ i * μ j)) < 1) :
    energy C (viable rate C A μ L d) L < 1 := by
  apply lt_of_le_of_lt _ he
  unfold energy
  refine sum_le_sum fun j hj => sum_le_sum fun i hi => ?_
  have hjd := lt_of_lt_of_le (mem_range.mp hj) hL
  have hid := lt_trans (mem_range.mp hi) hjd
  have hsub (r : ℕ) : viable rate C A μ L d r ⊆ A r := filter_subset _ _
  have hc : count C (viable rate C A μ L d i) (viable rate C A μ L d j) ≤ count C (A i) (A j) := by
    unfold count
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (hsub i)
      (fun _ _ _ => sum_nonneg fun _ _ => edge_nonneg C _ _))
    exact fun _ _ => sum_le_sum_of_subset_of_nonneg (hsub j) (fun _ _ _ => edge_nonneg C _ _)
  have hmi := hm i hid
  have hmj := hm j hjd
  have hvi := hn i hid
  have hvj := hn j hjd
  have hpi : 0 < ((viable rate C A μ L d i).card : ℝ) := lt_trans (by positivity) hvi
  have hpj : 0 < ((viable rate C A μ L d j).card : ℝ) := lt_trans (by positivity) hvj
  unfold density
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul hvi.le hvj.le (by positivity) hpi.le
  have hu := mul_le_mul_of_nonneg_left ht (count_nonneg C (A i) (A j))
  linarith [mul_le_mul_of_nonneg_right hc (mul_nonneg hmi.le hmj.le)]

lemma next_point {j : ℕ} (hj : j < d) (hl : L ≤ j)
    (hn : (j : ℝ) * (rate * μ j) < (viable rate C A μ L d j).card)
    {x : ℕ → ℝ} (hx : ∀ i < j, x i ∈ viable rate C A μ L d i) :
    ∃ y ∈ viable rate C A μ L d j, ∀ i < j, edge C (x i) y < 1 := by
  have hs : (∑ y ∈ viable rate C A μ L d j, ∑ i ∈ range j, edge C (x i) y) ≤ (j : ℝ) * (rate * μ j) := by
    rw [sum_comm]
    have hu : (∑ i ∈ range j, ∑ y ∈ viable rate C A μ L d j, edge C (x i) y)
        ≤ ∑ _i ∈ range j, rate * μ j := by
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      have hv := (mem_filter.mp (hx i hi')).2 j hj hl hi'
      exact le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun _ _ _ => edge_nonneg C _ _)) hv
    refine hu.trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  by_contra! h
  have h' : ∑ _y ∈ viable rate C A μ L d j, (1:ℝ) ≤
      ∑ y ∈ viable rate C A μ L d j, ∑ i ∈ range j, edge C (x i) y := by
    refine sum_le_sum fun y hy => ?_
    obtain ⟨i,hi,ht⟩ := h y hy
    exact ht.trans (single_le_sum (f:=fun i => edge C (x i) y)
      (fun _ _ => edge_nonneg C _ _) (mem_range.mpr hi))
  have h'' := h'.trans hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at h''
  exact (not_lt.mpr h'') hn

theorem prune_greedy (hL : L ≤ d) (hm : ∀ i < d, 0 < μ i)
    (hn : ∀ i < d, μ i / 4 < (viable rate C A μ L d i).card)
    (htop : ∀ j < d, L ≤ j → (j:ℝ) * (rate * μ j) < (viable rate C A μ L d j).card)
    (he : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * count C (A i) (A j) / (μ i * μ j)) < 1) :
    ∃ x : ℕ → ℝ, (∀ i < d, x i ∈ A i) ∧
      ∀ i < d, ∀ j < d, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
  have ha (i : ℕ) (hi : i < L) : 0 < (viable rate C A μ L d i).card := by
    have hi' := hi.trans_le hL
    have hmi := hm i hi'
    have hp : 0 < ((viable rate C A μ L d i).card : ℝ) := lt_trans (by positivity) (hn i hi')
    exact_mod_cast hp
  have go (t : ℕ) (ht : L ≤ t) (hd : t ≤ d) :
      ∃ x : ℕ → ℝ, (∀ i < t, x i ∈ viable rate C A μ L d i) ∧
        ∀ i < t, ∀ j < t, i ≠ j → x i ≠ x j → ¬ C (x i) (x j) := by
    induction t, ht using Nat.le_induction with
    | base => exact resolve C _ L ha (low_energy rate C A μ hL hm hn he)
    | succ t ht ih =>
      obtain ⟨x,hx,hc⟩ := ih (by omega)
      obtain ⟨y,hy,hy'⟩ := next_point rate C A μ hd ht (htop t hd ht) hx
      refine ⟨Function.update x t y,?_,?_⟩
      · intro i hi
        by_cases h : i = t
        · subst i
          simpa using hy
        rw [Function.update_of_ne h]
        exact hx i (by omega)
      · intro i hi j hj hij hxy hbad
        by_cases hit : i = t
        · subst i
          rw [Function.update_self,Function.update_of_ne hij.symm] at hxy hbad
          simpa [edge,hxy.symm,hbad] using hy' j (by omega)
        by_cases hjt : j = t
        · subst j
          rw [Function.update_self,Function.update_of_ne hij] at hxy hbad
          simpa [edge,hxy,hbad] using hy' i (by omega)
        rw [Function.update_of_ne hit,Function.update_of_ne hjt] at hxy hbad
        exact hc i (by omega) j (by omega) hij hxy hbad
  obtain ⟨x,hx,hc⟩ := go d hL le_rfl
  exact ⟨x,fun i hi => (mem_filter.mp (hx i hi)).1,hc⟩

lemma last_margin {t : ℝ} (ht : 4 ≤ t) :
    (t-1) * (1 / (t-1+1/t) + 1/t^4) < 1-2/t^4 := by
  have hp : 0 < t := by linarith
  have hq : 0 < t-1+1/t := by have := one_div_pos.mpr hp; linarith
  have hden : 0 < t * (t-1) + 1 := by nlinarith
  field_simp

  nlinarith [mul_nonneg (show 0 ≤ t-4 by linarith) (show 0 ≤ t^3 by positivity),
    mul_nonneg (show 0 ≤ t-4 by linarith) (show 0 ≤ t^2 by positivity),
    pow_le_pow_left₀ (show 0 ≤ (4:ℝ) by norm_num) ht 3]

#print axioms prune_greedy
#print axioms last_margin
end
end GN53.Full.Pick.Sharp




end AuditChooser

section AuditFinish



namespace GN53.Full
noncomputable section
open Finset Pick Pick.Sharp
open scoped Classical
set_option maxHeartbeats 1600000

def Contains (B : ℕ) (E P : Finset ℝ) :=
  ∀ c : ℝ → ℤ, (∀ x ∈ E, |c x| ≤ (B:ℤ)) → ∑ x ∈ E, (c x:ℝ)*x ∈ P

lemma Frame.extendSep {B d : ℕ} {P E : Finset ℝ} {A : ℕ → Finset ℝ}
    (f : Frame B d P A) (hB : 1 ≤ B) (he : Sep B E) (hp : Contains B E P)
    {x : ℕ → ℝ} (hx : ∀ i < d, x i ∈ A i)
    (hd : Disjoint E ((range d).image x)) :
    Sep B (E ∪ (range d).image x) := by
  intro c hc hn
  rw [sum_union hd, sum_image (f.inj hB hx)]
  have hc' : ∀ y ∈ E, |c y| ≤ (B:ℤ) := fun y hy => hc y (mem_union_left _ hy)
  have hcx : ∀ i < d, |(c ∘ x) i| ≤ (B:ℤ) := fun i hi =>
    hc (x i) (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi)))
  by_contra! h
  have hz := f.noCancel hx hcx (hp c hc') h
  have hn' : ∃ y ∈ E, c y ≠ 0 := by
    obtain ⟨y,hy,hne⟩ := hn
    rcases mem_union.mp hy with hye | hyt
    · exact ⟨y,hye,hne⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hyt
    exact (hne (hz i (mem_range.mp hi))).elim
  have eq : ∑ i ∈ range d,(c (x i):ℝ)*x i = 0 := sum_eq_zero fun i hi => by
    have hh : c (x i) = 0 := hz i (mem_range.mp hi)
    rw [hh,Int.cast_zero,zero_mul]
  rw [eq,add_zero] at h
  exact h.not_ge (he c hc' hn')

def Adj (N : ℝ → Finset ℝ) (x y : ℝ) := y ∈ N x

structure Pools (B t : ℕ) (N : ℝ → Finset ℝ) (R P : Finset ℝ) where
  A : ℕ → Finset ℝ
  μ : ℕ → ℝ
  L : ℕ
  rate : ℝ
  frame : Frame B t P A
  sub : ∀ i < t, A i ⊆ R
  cut : L ≤ t
  pos : ∀ i < t, 0 < μ i
  sizes : ∀ i < t, μ i / 4 < (viable rate (Adj N) A μ L t i).card
  room : ∀ j < t, L ≤ j → (j:ℝ) * (rate * μ j) < (viable rate (Adj N) A μ L t j).card
  edges : (∑ j ∈ range L, ∑ i ∈ range j,
      16 * Pick.count (Adj N) (A i) (A j) / (μ i * μ j)) < 1

theorem finish {Q N D} (ins : Instance Q N D) {B t : ℕ} (hB : 1 ≤ B)
    {E P : Finset ℝ} (hE : E ⊆ Q) (hf : Free N E) (hs : Sep B E)
    (hp : Contains B E P) (w : Pools B t N (Q \ cover N E) P) :
    ∃ s ⊆ Q, E ⊆ s ∧ s.card = t+E.card ∧ Free N s ∧ Sep B s := by
  obtain ⟨x,hx,hfree⟩ := prune_greedy w.rate (Adj N) w.A w.μ w.cut w.pos
    w.sizes w.room w.edges
  let T := (range t).image x
  have st : T ⊆ Q \ cover N E := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact w.sub i (mem_range.mp hi) (hx i (mem_range.mp hi))
  have dis : ∀ y ∈ E, ∀ z ∈ T, z ∉ N y :=
    fun y hy z hz hn => (mem_sdiff.mp (st hz)).2 (mem_biUnion.mpr ⟨y,hy,hn⟩)
  have hd : Disjoint E T := disjoint_left.mpr fun y hy hz =>
    dis y hy y hz (ins.self y (hE hy))
  have ht : T ⊆ Q := st.trans sdiff_subset
  refine ⟨E ∪ T,union_subset hE ht,subset_union_left,?_,?_,
    w.frame.extendSep hB hs hp hx hd⟩
  · rw [card_union_of_disjoint hd,show T.card=t by
          unfold T;rw [card_image_of_injOn (w.frame.inj hB hx),card_range],add_comm]
  intro y hy z hz hn
  rcases mem_union.mp hy with hy|hy <;> rcases mem_union.mp hz with hz|hz
  · exact hf y hy z hz hn
  · exact (dis y hy z hz hn).elim
  · exact (dis z hz y hy (ins.sym z (hE hz) y (ht hy) hn)).elim
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    by_contra h
    exact hfree i (mem_range.mp hi) j (mem_range.mp hj)
      (fun e => h (congrArg x e.symm)) (Ne.symm h) hn

/-- Only a simultaneous distribution and phase construction remains here. -/
def Supply (B : ℕ) := ∀ F : ℕ, ∃ K t₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ), Instance Q N D →
    ∀ R ⊆ Q, ∀ P : Finset ℝ, P.card ≤ (2*B+1)^F →
    ∀ t ≥ t₀, K*(B+1)^t ≤ R.card → Room t D R.card →
      Nonempty (Pools B t N R P)

theorem expand_of_supply {B} (hB : 1 ≤ B) (h : Supply B) : Expansion B := by
  intro F
  obtain ⟨K,t₀,hK,h⟩ := h F
  refine ⟨K,t₀,hK,?_⟩
  intro Q N D ins E hE hef hf hs t ht hm hr
  obtain ⟨P,hp,hp'⟩ := offsets B E
  obtain ⟨w⟩ := h Q N D ins _ sdiff_subset P (hp.trans
    (Nat.pow_le_pow_right (by omega) hef)) t ht hm hr
  exact finish ins hB hE hf hs hp' w

theorem chain {B} (hB : 1 ≤ B) (C : ℕ) (h : Supply B) : Reduction B C :=
  reduce hB C (expand_of_supply hB h)

#print axioms finish
#print axioms chain
end
end GN53.Full

end AuditFinish

section AuditScore

open Finset
namespace GN53.Full
noncomputable section
open Pick Pick.Sharp
set_option maxHeartbeats 1300000

def τ (t : ℕ) := (1:ℝ)/(4*t^4)
def farRate (t : ℕ) := (1:ℝ)/(t-1+1/(t:ℝ)^2)+τ t
def scale (L t i : ℕ) := if i < L then (1:ℝ)/2 else τ t

theorem slack {t : ℕ} (h : 4 ≤ t) :
    0 < τ t ∧ τ t ≤ 1/4 ∧ 0 < farRate t ∧
    ((t:ℝ)-1)*farRate t < 1-2*τ t := by
  have ht : (4:ℝ) ≤ t := by exact_mod_cast h
  have hp : (0:ℝ) < t := by linarith
  have hden : 0 < (t:ℝ)-1+1/(t:ℝ)^2 := by
    have : 0 < 1/(t:ℝ)^2 := by positivity
    linarith
  unfold farRate τ
  refine ⟨by positivity,?_,by positivity,?_⟩
  · have h1 : (1:ℝ) ≤ (t:ℝ)^4 := one_le_pow₀ (by linarith)
    field_simp
    nlinarith
  · have hd : (0:ℝ) < ((t:ℝ)-1)*t^2+1 := by
      have : 0 < (t:ℝ)-1 := by linarith
      positivity
    field_simp
    rw [mul_comm ((t:ℝ)-1)] at hd
    field_simp
    nlinarith [show (0:ℝ) ≤ (t:ℝ)^4 by positivity]

variable (N : ℝ → Finset ℝ) (A : ℕ → Finset ℝ) (μ : ℕ → ℝ) (L t : ℕ)

def penalty (i : ℕ) : ℝ :=
  ((((A i).card:ℝ)-μ i)/(scale L t i*μ i))^2 +
  (((A i).card:ℝ) - (viable (farRate t) (Adj N) A μ L t i).card)/(τ t * μ i)

def loss : ℝ :=
  ∑ i ∈ range t, penalty N A μ L t i

def edgeLoss : ℝ :=
  ∑ j ∈ range L, ∑ i ∈ range j,
      16 * Pick.count (Adj N) (A i) (A j) / (μ i * μ j)

lemma drop_nonneg (i : ℕ) :
    0 ≤ ((A i).card:ℝ) - (viable (farRate t) (Adj N) A μ L t i).card := by
  exact sub_nonneg.mpr (by exact_mod_cast card_le_card (show
    viable (farRate t) (Adj N) A μ L t i ⊆ A i from filter_subset _ _))

lemma penalty_pos {i : ℕ} (h : 0 < μ i) : 0 ≤ penalty N A μ L t i := by
  unfold penalty
  have hn := drop_nonneg N A μ L t i
  unfold τ
  positivity

lemma loss_bound (ht : 4 ≤ t) (hm : ∀ i < t, 0 < μ i) (hl : loss N A μ L t < 1)
    {i : ℕ} (hi : i < t) :
    (1 - scale L t i - τ t) * μ i <
      (viable (farRate t) (Adj N) A μ L t i).card := by
  have hb := lt_of_le_of_lt (single_le_sum (f := penalty N A μ L t)
    (fun j hj => penalty_pos N A μ L t (hm j (mem_range.mp hj))) (mem_range.mpr hi)) hl
  have hτ := (slack ht).1
  have hμ := hm i hi
  have hσ : 0 < scale L t i := by unfold scale;split <;> positivity
  have hn := div_nonneg (drop_nonneg N A μ L t i) (mul_pos hτ hμ).le
  unfold penalty at hb
  have hp := (div_lt_iff₀ (mul_pos hτ hμ)).mp (lt_of_le_of_lt
    (le_add_of_nonneg_left (sq_nonneg _)) hb)
  have hd := lt_of_le_of_lt (le_add_of_nonneg_right hn) hb
  have hq := (abs_lt_of_sq_lt_sq' (by simpa using hd) (by norm_num : (0:ℝ) ≤ 1)).1
  have hlow := (lt_div_iff₀ (mul_pos hσ hμ)).mp hq
  linarith

lemma from_score {B : ℕ} {R P : Finset ℝ}
    (ht : 4 ≤ t) (hL : L ≤ t) (hm : ∀ i < t, 0 < μ i)
    (sub : ∀ i < t, A i ⊆ R) (f : Frame B t P A)
    (hl : loss N A μ L t < 1) (he : edgeLoss N A μ L < 1) :
    Nonempty (Pools B t N R P) := by
  refine ⟨⟨A,μ,L,farRate t,f,sub,hL,hm,?_,?_,he⟩⟩
  · intro i hi
    have hs : scale L t i ≤ 1/2 := by
      unfold scale
      split
      · exact le_rfl
      · linarith [(slack ht).2.1]
    have hx : 1/4 ≤ 1 - scale L t i - τ t := by linarith [(slack ht).2.1]
    refine lt_of_le_of_lt ?_ (loss_bound N A μ L t ht hm hl hi)
    linarith [mul_le_mul_of_nonneg_right hx (hm i hi).le]
  · intro j hj hj'
    have h := loss_bound N A μ L t ht hm hl hj
    rw [scale,ite_eq_right (not_lt.mpr hj'), show 1-τ t-τ t=1-2*τ t by ring] at h
    have hji : (j:ℝ)+1 ≤ t := by exact_mod_cast hj
    rw [← mul_assoc]
    exact lt_trans (mul_lt_mul_of_pos_right (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (by linarith : (j:ℝ) ≤ t-1)
        (slack ht).2.2.1.le) (slack ht).2.2.2) (hm j hj)) h

#print axioms from_score
end
end GN53.Full

end AuditScore

section AuditCondGeom

namespace GN53.Full.Cond
open Finset
open scoped Classical
noncomputable section

def freq (a b : ℝ → ℤ) (x y : ℝ) := a x * b y - b x * a y

lemma mult_bound {Y : Finset ℝ} {a b : ℝ → ℤ} {x u : ℝ}
    (hs : spaced Y) (hu : 1/8 ≤ u)
    (hx : 0 < a x) (hb : ∀ y ∈ Y, 0 ≤ a y ∧ a y ≤ 6*a x)
    (hr : ∀ y ∈ Y, |(a y:ℝ)-u*y| ≤ 1/2) (k : ℤ) :
    (Y.filter fun y => freq a b x y = k).card ≤ (6 * Int.gcd (a x) (b x) + 1)*9 := by
  let g := Int.gcd (a x) (b x)
  let r := fun y => (g:ℝ)*a y / a x
  let s := fun y => 8*(u*y - a y + 1/2)
  have ax : 0 < (a x:ℝ) := by exact_mod_cast hx
  have gp : 0 < (g:ℝ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left (b x) hx.ne'
  have rr (y) (hy : y ∈ Y) : 0 ≤ r y ∧ r y ≤ 6*(g:ℝ) := by
    have h1 : 0 ≤ (a y:ℝ) := by exact_mod_cast (hb y hy).1
    have h2 : (a y:ℝ) ≤ 6*a x := by exact_mod_cast (hb y hy).2
    unfold r
    exact ⟨by positivity, (div_le_iff₀ ax).mpr (by nlinarith)⟩
  have ss (y) (hy : y ∈ Y) : 0 ≤ s y ∧ s y ≤ 8 := by
    unfold s
    constructor <;> linarith [(abs_le.mp (hr y hy)).1, (abs_le.mp (hr y hy)).2]
  let f := fun y => (⌊r y⌋₊,⌊s y⌋₊)
  suffices h : (Y.filter fun y => freq a b x y = k).card ≤
      ((range (6*g+1)) ×ˢ (range 9)).card by simpa [g] using h
  apply card_le_card_of_injOn f
  · intro y hy
    have hy' := (mem_filter.mp hy).1
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le
      (by push_cast; exact (rr y hy').2))),mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_le_of_le (by norm_num; exact (ss y hy').2)))⟩
  intro y hy z hz he
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  have close (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (e : ⌊p⌋₊ = ⌊q⌋₊) :
      |p-q| < 1 := by
    have ep := Nat.floor_le hp
    have ep' := Nat.lt_floor_add_one p
    rw [e] at ep ep'
    exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one q], by linarith [Nat.floor_le hq]⟩
  have e := close _ _ (rr y hy).1 (rr z hz).1 (congrArg Prod.fst he)
  let l := Int.gcdA (a x) (b x)*(a y-a z) + Int.gcdB (a x) (b x)*(b y-b z)
  have el : (g:ℤ)*(a y-a z) = a x*l := by
    unfold g l
    rw [Int.gcd_eq_gcd_ab]
    unfold freq at ey ez
    linear_combination Int.gcdB (a x) (b x) * (ez - ey)
  have el' : (g:ℝ)*((a y:ℝ)-a z) = (a x:ℝ)*l := by exact_mod_cast el
  have er : r y - r z = (l:ℝ) := by
    unfold r
    rw [← sub_div,← mul_sub,el',mul_div_cancel_left₀ _ ax.ne']
  rw [er] at e
  have hl : |l| < (1:ℤ) := by exact_mod_cast e
  have hz' : l = 0 := by have := abs_lt.mp hl; omega
  rw [hz',Int.cast_zero,mul_zero] at el'
  have ea := sub_eq_zero.mp ((mul_eq_zero.mp el').resolve_left gp.ne')
  have es := close _ _ (ss y hy).1 (ss z hz).1 (congrArg Prod.snd he)
  unfold s at es
  rw [ea,show 8 * (u*y-(a z:ℝ)+1/2) - 8 * (u*z-(a z:ℝ)+1/2) =
    (8*u)*(y-z) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 8*u)] at es
  by_contra hne
  exact es.not_ge (one_le_mul_of_one_le_of_one_le (by linarith) (hs y hy z hz hne))

#print axioms mult_bound
end
end GN53.Full.Cond

end AuditCondGeom

section AuditProject

namespace GN53.Full.Project
noncomputable section
open Finset Pick Pick.Sharp
open scoped Classical
set_option maxHeartbeats 1500000

variable {Ω : Type*}

/-- A positive normalized average, e.g. a finite distribution on hit patterns. -/
structure Avg (Ω : Type*) where
  E : (Ω → ℝ) →ₗ[ℝ] ℝ
  mono : ∀ {f g : Ω → ℝ}, (∀ w, f w ≤ g w) → E f ≤ E g
  const : ∀ c : ℝ, E (fun _ => c) = c

variable (p : Avg Ω)

lemma Avg.add (f g : Ω → ℝ) :
    p.E (fun w => f w + g w) = p.E f + p.E g := map_add p.E f g

lemma Avg.mul (a : ℝ) (f : Ω → ℝ) :
    p.E (fun w => a * f w) = a * p.E f := map_smul p.E a f

lemma Avg.div (f : Ω → ℝ) (a : ℝ) :
    p.E (fun w => f w / a) = p.E f / a := by
  simp only [div_eq_inv_mul, p.mul]

lemma Avg.sum {α : Type*} (S : Finset α) (f : α → Ω → ℝ) :
    p.E (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, p.E (f i) := by
  rw [← map_sum]
  congr 1
  ext w
  simp

def ind (a : Prop) : ℝ := if a then 1 else 0

lemma ind_nn (a : Prop) : 0 ≤ ind a := by unfold ind; split <;> norm_num

variable {N : ℝ → Finset ℝ} {V : Ω → ℕ → Finset ℝ} {μ : ℕ → ℝ}
    {L t B : ℕ} {R P : Finset ℝ} {bad : ℝ → Ω → Prop}

theorem pools_of_cost
    (ht : 4 ≤ t) (hL : L ≤ t) (hm : ∀ i < t, 0 < μ i)
    (sub : ∀ w, ∀ i < t, V w i ⊆ R)
    (frame : ∀ w, (∀ s ∈ P, ¬ bad s w) → Nonempty (Frame B t P (V w)))
    (cost : p.E (fun w => loss N (V w) μ L t) +
      p.E (fun w => edgeLoss N (V w) μ L) +
      (∑ s ∈ P, p.E (fun w => ind (bad s w))) < 1) :
    Nonempty (Pools B t N R P) := by
  rw [← p.sum P (fun s w => ind (bad s w)), ← p.add, ← p.add] at cost
  by_contra hn
  apply cost.not_ge
  rw [← p.const 1]
  apply p.mono
  intro w
  have ha : 0 ≤ loss N (V w) μ L t :=
    sum_nonneg fun i hi => penalty_pos _ _ _ _ _ (hm i (mem_range.mp hi))
  have hb : 0 ≤ edgeLoss N (V w) μ L := by
    refine sum_nonneg fun j hj => sum_nonneg fun i hi => ?_
    have hj' := (mem_range.mp hj).trans_le hL
    exact div_nonneg (mul_nonneg (by norm_num) (count_nonneg _ _ _))
      (mul_pos (hm i ((mem_range.mp hi).trans hj')) (hm j hj')).le
  have hc : 0 ≤ ∑ s ∈ P, ind (bad s w) := sum_nonneg fun _ _ => ind_nn _
  by_cases h : ∀ s ∈ P, ¬ bad s w
  · obtain ⟨f⟩ := frame w h
    by_cases hl : loss N (V w) μ L t < 1
    · have he : ¬ edgeLoss N (V w) μ L < 1 :=
        fun he => hn (from_score N (V w) μ L t ht hL hm (sub w) f hl he)
      linarith
    · linarith
  push Not at h
  obtain ⟨s,hs,hbad⟩ := h
  have hx := single_le_sum (f := fun s => ind (bad s w)) (fun _ _ => ind_nn _) hs
  rw [show ind (bad s w) = 1 by simp [ind,hbad]] at hx
  linarith

def budget (μ v : ℕ → ℝ) (e : ℕ → ℕ → ℝ) (L t : ℕ) (q : ℝ) :=
  (∑ i ∈ range t, (v i / (scale L t i * μ i)^2 + (t:ℝ)*q/τ t)) +
  ∑ j ∈ range L, ∑ i ∈ range j, 16 * e i j / (μ i * μ j)

variable {v : ℕ → ℝ} {e : ℕ → ℕ → ℝ} {q η : ℝ}

theorem pools_of_moments
    (ht : 4 ≤ t) (hL : L ≤ t) (hm : ∀ i < t, 0 < μ i)
    (sub : ∀ w, ∀ i < t, V w i ⊆ R)
    (frame : ∀ w, (∀ s ∈ P, ¬ bad s w) → Nonempty (Frame B t P (V w)))
    (off : ∀ s ∈ P, p.E (fun w => ind (bad s w)) ≤ 2*η)
    (var : ∀ i < t, p.E (fun w => (((V w i).card:ℝ)-μ i)^2) ≤ v i)
    (drop : ∀ i < t, p.E (fun w => ((V w i).card:ℝ) -
      (viable (farRate t) (Adj N) (V w) μ L t i).card) ≤ t*q*μ i)
    (edges : ∀ j < L, ∀ i < j, p.E (fun w =>
      Pick.count (Adj N) (V w i) (V w j)) ≤ e i j)
    (small : budget μ v e L t q + P.card*(2*η) < 1) :
    Nonempty (Pools B t N R P) := by
  apply pools_of_cost p ht hL hm sub frame
  apply lt_of_le_of_lt _ small
  unfold budget
  refine add_le_add (add_le_add ?_ ?_) ?_
  · unfold loss
    rw [p.sum _ (fun i w => penalty N (V w) μ L t i)]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hp := hm i hi'
    have hτ := (slack ht).1
    unfold penalty
    simp only [div_pow, p.add, p.div]
    refine add_le_add (div_le_div_of_nonneg_right (var i hi') (sq_nonneg _)) ?_
    refine (div_le_div_of_nonneg_right (drop i hi') (mul_pos hτ hp).le).trans ?_
    exact le_of_eq (by field_simp)
  · unfold edgeLoss
    rw [p.sum _ (fun j w => ∑ i ∈ range j,
      16 * Pick.count (Adj N) (V w i) (V w j) / (μ i * μ j))]
    refine sum_le_sum fun j hj => ?_
    rw [p.sum _ (fun i w => 16 * Pick.count (Adj N) (V w i) (V w j) / (μ i * μ j))]
    refine sum_le_sum fun i hi => ?_
    have hj' := (mem_range.mp hj).trans_le hL
    rw [p.div,p.mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (edges j (mem_range.mp hj) i (mem_range.mp hi)) (by norm_num))
      (mul_pos (hm i ((mem_range.mp hi).trans hj')) (hm j hj')).le
  · simpa using (sum_le_sum off)

def overload (N : ℝ → Finset ℝ) (V : Ω → ℕ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (x : ℝ) (j : ℕ) (w : Ω) :=
  farRate t * μ j < ∑ y ∈ V w j, edge (Adj N) x y

variable {A : ℕ → Finset ℝ} {δ : ℕ → ℝ}

lemma drop_bound {i : ℕ}
    (sub : ∀ w, V w i ⊆ A i) (mean : μ i = (A i).card * δ i)
    (hq : 0 ≤ δ i * q)
    (joint : ∀ x ∈ A i, ∀ j < t, L ≤ j → i < j →
      p.E (fun w => ind (x ∈ V w i ∧ overload N V μ t x j w)) ≤ δ i * q) :
    p.E (fun w => ((V w i).card:ℝ) -
      (viable (farRate t) (Adj N) (V w) μ L t i).card) ≤ t*q*μ i := by
  let J := (range t).filter (fun j => L ≤ j ∧ i < j)
  let f := fun x j w => ind (x ∈ V w i ∧ overload N V μ t x j w)
  refine le_trans (b := p.E (fun w => ∑ x ∈ A i, ∑ j ∈ J, f x j w)) ?_ ?_
  · apply p.mono
    intro w
    let U := viable (farRate t) (Adj N) (V w) μ L t i
    have hu : U ⊆ V w i := filter_subset _ _
    have hcard := card_le_card hu
    have heq : ((V w i).card:ℝ) - U.card = ∑ _x ∈ V w i \ U, (1:ℝ) := by
      simp [card_sdiff_of_subset hu, Nat.cast_sub hcard]
    rw [heq]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (sdiff_subset.trans (sub w)) (fun _ _ _ => sum_nonneg fun _ _ => ind_nn _))
    intro x hx
    obtain ⟨hmem,hn⟩ := mem_sdiff.mp hx
    simp only [U,viable,mem_filter,hmem,true_and] at hn
    push Not at hn
    obtain ⟨j,hj,hL,hij,ho⟩ := hn
    have hJ : j ∈ J := mem_filter.mpr ⟨mem_range.mpr hj,hL,hij⟩
    apply le_trans _ (single_le_sum (f := fun j => f x j w) (fun _ _ => ind_nn _) hJ)
    simp [f,ind,hmem,overload,ho]
  · rw [p.sum _ (fun x w => ∑ j ∈ J, f x j w)]
    refine (sum_le_sum (g := fun _ => (t:ℝ)*(δ i*q)) ?_).trans ?_
    · intro x hx
      rw [p.sum J (f x)]
      refine (sum_le_sum (g := fun _ => δ i * q) ?_).trans ?_
      · intro j hj
        obtain ⟨hj,hL,hij⟩ := mem_filter.mp hj
        exact joint x hx j (mem_range.mp hj) hL hij
      simp only [sum_const,nsmul_eq_mul]
      have hc : J.card ≤ t := (card_filter_le _ _).trans (le_of_eq (card_range t))
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq
    simp only [sum_const,nsmul_eq_mul,mean]
    exact le_of_eq (by ring)

#print axioms pools_of_moments
#print axioms drop_bound

end
end GN53.Full.Project

end AuditProject

section AuditCond



namespace GN53.Full.Cond
noncomputable section
open Finset MeasureTheory Project
open scoped Classical

def phase (a b : ℝ → ℤ) (p : ℝ × ℝ) (y : ℝ) : ℝ := p.1*a y + p.2*b y
def shift (a b : ℝ → ℤ) (x : ℝ) (p : ℝ × ℝ) (l : ℝ) : ℝ × ℝ :=
  (p.1 - l*b x, p.2 + l*a x)

lemma shifted (a b : ℝ → ℤ) (x y : ℝ) (p : ℝ × ℝ) (l : ℝ) :
    phase a b (shift a b x p l) y = phase a b p y + l*freq a b x y := by
  simp only [phase,shift,freq,Int.cast_sub,Int.cast_mul]
  ring

lemma fixed (a b : ℝ → ℤ) (x : ℝ) (p : ℝ × ℝ) (l : ℝ) :
    phase a b (shift a b x p l) x = phase a b p x := by
  rw [shifted]
  simp [freq,mul_comm]

def centered (Y : Finset ℝ) (n : ℝ → ℤ) (c : ℝ → ℝ)
    (J : ℝ → Prop) (δ l : ℝ) :=
  ∑ y ∈ Y.filter (fun y => n y ≠ 0), (ind (J (c y + l*n y)) - δ)

/-- The frequency input is uniform in the translates, with zero removed. -/
def Moment (ν : Measure ℝ) (J : ℝ → Prop) (δ W : ℝ) (m h : ℕ) : Prop :=
  ∀ (Y : Finset ℝ) (n : ℝ → ℤ) (c : ℝ → ℝ), Y.card ≤ m →
    (∀ k : ℤ, (Y.filter fun y => n y = k).card ≤ h) →
    Integrable (fun l => (centered Y n c J δ l)^2) ν ∧
    (∫ l, (centered Y n c J δ l)^2 ∂ν) ≤ W

lemma count_bound {Y : Finset ℝ} {n : ℝ → ℤ} {h : ℕ}
    (hz : (Y.filter fun y => n y = 0).card ≤ h)
    (c : ℝ → ℝ) (J : ℝ → Prop) {δ : ℝ} (hd : 0 ≤ δ) (l : ℝ) :
    (∑ y ∈ Y, ind (J (c y + l*n y))) ≤ h + Y.card * δ + centered Y n c J δ l := by
  let f := fun y => ind (J (c y + l*n y))
  have z : ∑ y ∈ Y.filter (fun y => n y = 0), f y ≤ (h:ℝ) := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans ?_
    · intro y _
      unfold f ind
      split <;> norm_num
    · simpa using (show ((Y.filter fun y => n y = 0).card:ℝ) ≤ h by exact_mod_cast hz)
  have hn : ((Y.filter fun y => n y ≠ 0).card:ℝ) ≤ Y.card := by
    exact_mod_cast card_filter_le Y (fun y => n y ≠ 0)
  have e := sum_filter_add_sum_filter_not Y (fun y => n y = 0) f
  change (∑ y ∈ Y, f y) ≤ _
  rw [← e]
  unfold centered
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold f at *
  simp only [ne_eq] at *
  linarith [mul_le_mul_of_nonneg_right hn hd]

lemma cheb {ν : Measure ℝ} {Z : ℝ → ℝ} {P : ℝ → Prop} {r q : ℝ}
    (hr : 0 < r) (hint : Integrable (fun l => (Z l)^2) ν)
    (hvar : (∫ l, (Z l)^2 ∂ν) ≤ q*r^2) (ht : ∀ l, P l → r ≤ Z l) :
    (∫ l, ind (P l) ∂ν) ≤ q := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  rw [← integral_mul_const]
  refine le_trans ?_ hvar
  by_cases hi : Integrable (fun l => ind (P l) * r^2) ν
  · apply integral_mono hi hint
    intro l
    by_cases e : P l
    · simpa [ind,e] using (pow_le_pow_left₀ hr.le (ht l e) 2)
    · simp [ind,e,sq_nonneg]
  · rw [integral_undef hi]
    exact integral_nonneg fun _ => sq_nonneg _

def neighbors (N : ℝ → Finset ℝ) (x : ℝ) (U : Finset ℝ) :=
  U.filter fun y => x ≠ y ∧ (Adj N x y ∨ Adj N y x)

lemma load_eq (N : ℝ → Finset ℝ) (x : ℝ) (U : Finset ℝ)
    (J : ℝ → Prop) (a b : ℝ → ℤ) (p : ℝ × ℝ) (l : ℝ) :
    (∑ y ∈ U.filter (fun y => J (phase a b (shift a b x p l) y)), Pick.edge (Adj N) x y) =
    ∑ y ∈ neighbors N x U, ind (J (phase a b p y + l*freq a b x y)) := by
  unfold neighbors
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro y _
  rw [shifted]
  unfold Pick.edge ind
  split <;> split <;> simp_all

#print axioms load_eq
#print axioms cheb
end
end GN53.Full.Cond

end AuditCond

section AuditTargets

namespace GN53.Full
noncomputable section
open Finset
set_option maxHeartbeats 1200000

def radius (B i : ℕ) : ℝ := 1 / (4 * B * (i+1:ℝ)*(i+2))
lemma radius_sum {B : ℕ} (hb : 1 ≤ B) (t : ℕ) :
    B * (∑ i ∈ range t, radius B i) < (1:ℝ)/4 := by
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have e : (B:ℝ) * (∑ i ∈ range t, radius B i) = 1/4 - 1/(4*((t:ℝ)+1)) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
      unfold radius
      rw [show (t:ℝ)+1+1 = t+2 by ring]
      field_simp
      ring
  rw [e]
  exact sub_lt_self _ (by positivity)

def width (B t : ℕ) (η : ℝ) (i : ℕ) : ℝ :=
  η * (Real.sqrt (B+1))^i / (4*B*((B:ℝ)+1)^t)

def acc (B t : ℕ) (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => ((B:ℝ)+1)*acc B t η i + width B t η i

def target (B t : ℕ) (η : ℝ) (i : ℕ) : ℝ :=
    B * acc B t η i + width B t η i

lemma target_sum (B t : ℕ) (η : ℝ) (i : ℕ) :
    ∑ j ∈ range i, target B t η j = acc B t η i := by
  induction i with
  | zero => simp [acc]
  | succ i ih =>
    rw [sum_range_succ,ih,acc]
    unfold target
    ring

lemma target_step (B t : ℕ) (η : ℝ) (i : ℕ) :
    target B t η i = B * (∑ j ∈ range i, target B t η j) + width B t η i := by
  rw [target_sum]
  rfl

lemma target_total {B : ℕ} (hb : 1 ≤ B) (t : ℕ) {η : ℝ} (hη : 0 < η) :
    B * (∑ i ∈ range t, target B t η i) < η := by
  let b := (B:ℝ)+1
  let a := Real.sqrt b
  have hb' : 2 ≤ b := by unfold b;have h : (1:ℝ) ≤ B := by exact_mod_cast hb
                         linarith
  have hb0 : 0 < b := by linarith
  have hB : 0 < (B:ℝ) := by exact_mod_cast hb
  have ha : 0 < a := Real.sqrt_pos.mpr hb0
  have ha2 : a^2 = b := Real.sq_sqrt hb0.le
  have hab : 1 ≤ 2*(b-a) := by nlinarith [sq_nonneg (a-3/2)]
  have aux (j : ℕ) : 4*b^t * (B * (∑ i ∈ range j, target B t η i)) ≤
      2*η*(b^j-a^j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,target_step B t η j,pow_succ b j,pow_succ a j]
      have hw : 4*b^t*(B*width B t η j) = η*a^j := by
        change 4*b^t*(B*(η*a^j / (4*B*b^t))) = _
        field_simp
      have eq : 4*b^t*(B*((∑ i ∈ range j,target B t η i) +
          (B * (∑ i ∈ range j,target B t η i) + width B t η j))) =
          b*(4*b^t*(B*(∑ i ∈ range j,target B t η i))) + η*a^j := by
        rw [← hw,show b = (B:ℝ)+1 from rfl]
        ring
      rw [eq]
      nlinarith only [mul_le_mul_of_nonneg_left ih hb0.le,
        mul_le_mul_of_nonneg_left hab (show 0 ≤ η*a^j by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 4*b^t by positivity)
  nlinarith only [aux t,show 0 < η*b^t by positivity,show 0 < η*a^t by positivity]

#print axioms target_total
#print axioms radius_sum
end
end GN53.Full

end AuditTargets

section AuditProjection

open Finset
namespace GN53.Full
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

def rounded (x : ℝ) : ℤ := ⌊x + 1/2⌋
lemma uniqueRound {w : ℤ} {r : ℝ} (h : |(w:ℝ) + r| < 1/2) : w = rounded (-r) := by
  unfold rounded
  symm
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith [(abs_lt.mp h).1,(abs_lt.mp h).2]

structure Marks (B : ℕ) (R : Finset ℝ) where
  u : ℝ
  v : ℝ
  a : ℝ → ℤ
  b : ℝ → ℤ
  pool : ℕ → Finset ℝ
  hu : |u| ≤ 1/4
  hv : |v| ≤ 1/4
  inside : ∀ i, pool i ⊆ R
  ha : ∀ i, ∀ x ∈ pool i, |(a x:ℝ)-u*x| ≤ radius B i
  hb : ∀ i, ∀ x ∈ pool i, |(b x:ℝ)-v*x| ≤ radius B i

namespace Marks
variable {B t : ℕ} {R P : Finset ℝ} (w : Marks B R)
def offset (s : ℝ) := (rounded (-(w.u*s)),rounded (-(w.v*s)))

def bad (η s : ℝ) (ω : ℝ × ℝ) : Prop :=
  w.offset s ≠ (0,0) ∧ ∃ l : ℤ,
    |ω.1*(w.offset s).1+ω.2*(w.offset s).2+l| < η

def raw (ω : ℝ × ℝ) (x : ℝ) : ℝ := ω.1*w.a x + ω.2*w.b x
def hits (t : ℕ) (η : ℝ) (ω : ℝ × ℝ) (i : ℕ) :=
  (w.pool i).filter fun x =>
    B*(∑ j ∈ range i,target B t η j) < Int.fract (w.raw ω x) ∧
    Int.fract (w.raw ω x) ≤ target B t η i

theorem frame (hB : 1 ≤ B) {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1)
    (ω : ℝ × ℝ) (ho : ∀ s ∈ P, ¬ w.bad η s ω) :
    Nonempty (Frame B t P (w.hits t η ω)) := by
  refine ⟨⟨w.u,w.v,ω.1,ω.2,η,radius B,target B t η,w.a,w.b,
    fun x => -⌊w.raw ω x⌋,w.hu,w.hv,h1,radius_sum hB t,target_total hB t hη,
    fun i _ x hx => w.ha i x (mem_filter.mp hx).1,
    fun i _ x hx => w.hb i x (mem_filter.mp hx).1,?_,?_,?_⟩⟩
  · intro i _ x hx
    rw [Int.cast_neg,← sub_eq_add_neg]
    change |Int.fract (w.raw ω x)| ≤ _
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (mem_filter.mp hx).2.2
  · intro i _ x hx
    rw [Int.cast_neg,← sub_eq_add_neg]
    exact (mem_filter.mp hx).2.1
  · intro s hs a b ha hb hn l
    by_contra! h
    have he : w.offset s = (a,b) := Prod.ext (uniqueRound ha).symm (uniqueRound hb).symm
    apply ho s hs
    unfold bad
    rw [he]
    exact ⟨fun e => hn.elim (fun ha => ha (congrArg Prod.fst e)) (fun hb => hb (congrArg Prod.snd e)), l,h⟩

#print axioms frame
end Marks
end
end GN53.Full

end AuditProjection

section AuditCondJoint


namespace GN53.Full.Cond
noncomputable section
open Finset MeasureTheory Project
open scoped Classical

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

def arc (B t : ℕ) (η : ℝ) (j : ℕ) (r : ℝ) :=
  B*(∑ k ∈ range j, target B t η k) < Int.fract r ∧ Int.fract r ≤ target B t η j

def cap (t : ℕ) := (6*t^12+1)*9

structure Geometry (w : Marks B R) (t : ℕ) : Prop where
  dist : spaced R
  slope : 1/8 ≤ w.u
  band : ∃ X : ℝ, 8 ≤ X ∧ ∀ y ∈ R, X ≤ y ∧ y ≤ 2*X
  gcd : ∀ i < t, ∀ x ∈ w.pool i, Int.gcd (w.a x) (w.b x) ≤ t^12

lemma Geometry.bound (g : Geometry w t) (hB : 1 ≤ B) (hi : i < t) (hx : x ∈ w.pool i)
    (j : ℕ) (N : ℝ → Finset ℝ) (k : ℤ) :
    ((neighbors N x (w.pool j)).filter fun y => freq w.a w.b x y = k).card ≤ cap t := by
  obtain ⟨X,hX,h⟩ := g.band
  have hr (l : ℕ) (y) (hy : y ∈ w.pool l) : |(w.a y:ℝ)-w.u*y| ≤ 1/2 := by
    refine (w.ha l y hy).trans ?_
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
    unfold radius
    have he : (4:ℝ) ≤ 4*B*((l:ℝ)+1)*((l:ℝ)+2) := by
      have : (4:ℝ) ≤ 4*B*((l:ℝ)+1) := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hu := g.slope
  have hx' := h x (w.inside i hx)
  have huX : 1 ≤ w.u * X := by nlinarith
  have hh : (1:ℝ)/2 ≤ w.a x := by nlinarith [(abs_le.mp (hr i x hx)).1]
  have hx0 : (0:ℝ) < w.a x := by linarith
  have sub : neighbors N x (w.pool j) ⊆ w.pool j := filter_subset _ _
  have sy := sub.trans (w.inside j)
  refine (mult_bound (fun y hy z hz => g.dist y (sy hy) z (sy hz)) hu
    (by exact_mod_cast hx0) ?_ (fun y hy => hr j y (sub hy)) k).trans ?_
  rotate_left
  · unfold cap
    have := g.gcd i hi x hx
    omega
  intro y hy
  have hy' := h y (sy hy)
  have h1 := (abs_le.mp (hr j y (sub hy))).1
  have h2 := (abs_le.mp (hr j y (sub hy))).2
  have h3 := (abs_le.mp (hr i x hx)).1
  have e : (0:ℝ) ≤ w.a y ∧ (w.a y:ℝ) ≤ 6*w.a x := by constructor <;> nlinarith
  exact_mod_cast e

def jointInd (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (i j : ℕ) (p : ℝ × ℝ) :=
  ind (x ∈ w.hits t η p i ∧ overload N (w.hits t η) μ t x j p)

structure Input (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (j : ℕ) (ν : Measure ℝ) (W q : ℝ) : Prop where
  pos : 0 < μ j
  width_nn : 0 ≤ width B t η j
  moment : Moment ν (arc B t η j) (width B t η j) W R.card (cap t)
  room : (cap t:ℝ) + (neighbors N x (w.pool j)).card * width B t η j +
      τ t * μ j / 2 ≤ farRate t * μ j
  variance : W ≤ q * (τ t * μ j / 2)^2

lemma fiber (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (h : Input w N μ t η x j ν W q)
    (p : ℝ × ℝ) :
    (∫ l, jointInd w N μ t η x i j (shift w.a w.b x p l) ∂ν) ≤
      q * ind (x ∈ w.hits t η p i) := by
  let Y := neighbors N x (w.pool j)
  have sy : Y ⊆ R := (filter_subset _ _).trans (w.inside j)
  have mult := g.bound hB hi hx j N
  obtain ⟨hint,hvar⟩ := h.moment Y (freq w.a w.b x) (phase w.a w.b p)
    (card_le_card sy) mult
  have src (l : ℝ) : x ∈ w.hits t η (shift w.a w.b x p l) i ↔ x ∈ w.hits t η p i := by
    simp only [Marks.hits,mem_filter,show w.raw (shift w.a w.b x p l) x = w.raw p x
      from fixed w.a w.b x p l]
  by_cases he : x ∈ w.hits t η p i
  · rw [show ind (x ∈ w.hits t η p i) = 1 by simp [ind,he],mul_one]
    unfold jointInd
    apply cheb (half_pos (mul_pos (slack ht).1 h.pos)) hint (hvar.trans h.variance)
    intro l hl
    have ho := hl.2
    unfold overload at ho
    have ee : w.hits t η (shift w.a w.b x p l) j =
        (w.pool j).filter (fun y => arc B t η j (phase w.a w.b (shift w.a w.b x p l) y)) := by
      ext y
      unfold Marks.hits
      exact Iff.trans (@Finset.mem_filter _ _ _ _ y)
        (Iff.trans (by exact Iff.rfl) (@Finset.mem_filter _ (fun z => arc B t η j
          (phase w.a w.b (shift w.a w.b x p l) z)) _ (w.pool j) y).symm)
    rw [ee,load_eq N x (w.pool j) (arc B t η j) w.a w.b p l] at ho
    have hb := count_bound (mult 0) (phase w.a w.b p) (arc B t η j) h.width_nn l
    unfold Y at *
    linarith only [ho,hb,h.room]
  · simp [jointInd,src,he,ind]

theorem joint (p : Avg (ℝ × ℝ)) (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (h : Input w N μ t η x j ν W q)
    (hit : p.E (fun z => ind (x ∈ w.hits t η z i)) = width B t η i)
    (law : p.E (jointInd w N μ t η x i j) =
      p.E (fun z => ∫ l, jointInd w N μ t η x i j (shift w.a w.b x z l) ∂ν)) :
    p.E (fun z => ind (x ∈ w.hits t η z i ∧ overload N (w.hits t η) μ t x j z)) ≤
      width B t η i * q := by
  change p.E (jointInd w N μ t η x i j) ≤ _
  rw [law, mul_comm, ← hit, ← p.mul]
  exact p.mono (fiber g hB ht hi hx h)

#print axioms Geometry.bound
#print axioms joint
end
end GN53.Full.Cond

end AuditCondJoint

section AuditTorus

namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Finset Project Cond
open scoped Classical
set_option maxHeartbeats 1800000

def unit : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance ip : IsProbabilityMeasure unit := ⟨by simp [unit]⟩
def square := unit.prod unit
instance ip2 : IsProbabilityMeasure square := by unfold square; infer_instance

theorem translate (f : ℝ → ℝ) (hf : Function.Periodic f 1) (c : ℝ) :
    (∫ x, f (x+c) ∂unit) = ∫ x, f x ∂unit := by
  unfold unit
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using hf.intervalIntegral_add_eq c 0

lemma integr {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  (integrable_const (μ:=μ) (1:ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa using hb x)

theorem move (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (h1 : ∀ x y : ℝ, f (x+1,y) = f (x,y)) (h2 : ∀ x y : ℝ, f (x,y+1) = f (x,y))
    (a b : ℝ) :
    (∫ z, f (z.1+a,z.2+b) ∂square) = ∫ z, f z ∂square := by
  unfold square
  have h : Integrable (fun z : ℝ × ℝ => f (z.1+a,z.2+b)) (unit.prod unit) :=
    integr (hf.comp (show Measurable (fun z : ℝ × ℝ => (z.1+a,z.2+b)) by fun_prop)) (fun _ => hb _)
  rw [integral_prod _ h,
    integral_prod _ (integr hf hb)]
  have e (x : ℝ) : (∫ y, f (x+a,y+b) ∂unit) = ∫ y, f (x+a,y) ∂unit :=
    translate (fun y => f (x+a,y)) (h2 (x+a)) b
  simp only [e]
  apply translate (fun x => ∫ y, f (x,y) ∂unit) _ a
  intro x
  simp only [h1]

theorem fiberwise {ν : Measure ℝ} [IsProbabilityMeasure ν] (a b : ℝ → ℤ) (x : ℝ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hb : ∀ z, |f z| ≤ 1)
    (h1 : ∀ u v : ℝ, f (u+1,v) = f (u,v)) (h2 : ∀ u v : ℝ, f (u,v+1) = f (u,v)) :
    (∫ z, (∫ l, f (shift a b x z l) ∂ν) ∂square) = ∫ z, f z ∂square := by
  have hi : Integrable (fun z : (ℝ × ℝ) × ℝ => f (shift a b x z.1 z.2)) (square.prod ν) :=
    integr (hf.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => shift a b x z.1 z.2)
      by unfold shift; fun_prop)) (fun _ => hb _)
  have e (l : ℝ) : (∫ z, f (shift a b x z l) ∂square) = ∫ z, f z ∂square := by
    simpa only [shift,sub_eq_add_neg] using move f hf hb h1 h2 (-(l*b x)) (l*a x)
  rw [integral_integral_swap hi]
  simp only [e]
  simp
#print axioms fiberwise
end
end GN53.Full.Torus

end AuditTorus

section AuditUniform

namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project
set_option maxHeartbeats 1800000

def lin (a b : ℤ) (z : ℝ × ℝ) : ℝ := z.1*a + z.2*b
structure Test (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  bound : ∀ x, |f x| ≤ 1
  period : ∀ x, ∀ n : ℤ, f (x+n) = f x

variable {f g : ℝ → ℝ} {a b c d : ℤ}

lemma Test.inv (h : Test f) (a b : ℤ) (z : ℝ × ℝ) (m n : ℤ) :
    f (lin a b (z.1+m,z.2+n)) = f (lin a b z) := by
  rw [show lin a b (z.1+m,z.2+n) = lin a b z + ((m*a+n*b:ℤ):ℝ) by
    simp only [lin,Int.cast_add,Int.cast_mul]; ring, h.period]

lemma transport (F : ℝ × ℝ → ℝ) (hf : Measurable F) (hb : ∀ z, |F z| ≤ 1)
    (hp : ∀ z : ℝ × ℝ, ∀ m n : ℤ, F (z.1+m,z.2+n) = F z) (u v : ℝ) :
    (∫ z, F z ∂square) = ∫ z, (∫ l, F (z.1+u*l,z.2+v*l) ∂unit) ∂square := by
  have hi : Integrable (fun z : (ℝ × ℝ) × ℝ => F (z.1.1+u*z.2,z.1.2+v*z.2)) (square.prod unit) :=
    integr (hf.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ =>
      (z.1.1+u*z.2,z.1.2+v*z.2)) by fun_prop)) (fun _ => hb _)
  have e (l : ℝ) : (∫ z, F (z.1+u*l,z.2+v*l) ∂square) = ∫ z, F z ∂square :=
    move F hf hb (fun x y => by simpa using hp (x,y) 1 0)
      (fun x y => by simpa using hp (x,y) 0 1) _ _
  rw [integral_integral_swap hi]
  simp [e]

lemma rotate (h : Test f) (a b : ℤ) (u v : ℝ) (e : u*a+v*b=1) (z : ℝ × ℝ) :
    (∫ l, f (lin a b (z.1+u*l,z.2+v*l)) ∂unit) = ∫ l, f l ∂unit := by
  have eq (l : ℝ) : lin a b (z.1+u*l,z.2+v*l) = l + lin a b z := by
    unfold lin
    linear_combination l*e
  simp only [eq]
  exact translate f (fun x => by simpa using h.period x 1) _

theorem uniform (h : Test f) (hn : (a,b) ≠ (0,0)) :
    (∫ z, f (lin a b z) ∂square) = ∫ l, f l ∂unit := by
  obtain ⟨u,v,e⟩ : ∃ u v : ℝ, u*a+v*b=1 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun e => hn (by simp [ha,e])
      exact ⟨0,(b:ℝ)⁻¹, by simp [hb]⟩
    exact ⟨(a:ℝ)⁻¹,0, by simp [ha]⟩
  rw [transport (fun z => f (lin a b z)) (h.meas.comp (show Measurable (lin a b) by unfold lin; fun_prop))
    (fun _ => h.bound _) (h.inv a b) u v]
  simp only [rotate h a b u v e]
  simp

theorem independent (h : Test f) (k : Test g) (he : a*d-b*c ≠ 0) :
    (∫ z, f (lin a b z) * g (lin c d z) ∂square) =
      (∫ l, f l ∂unit) * ∫ l, g l ∂unit := by
  let D := (a:ℝ)*d-b*c
  have hD : D ≠ 0 := by unfold D; exact_mod_cast he
  let u := -((b:ℝ)/D)
  let v := (a:ℝ)/D
  have e : u*c+v*d=1 := by
    unfold u v
    field_simp
    unfold D
    ring
  have eq (z : ℝ × ℝ) (l : ℝ) : lin a b (z.1+u*l,z.2+v*l) = lin a b z := by
    unfold lin u v
    ring
  have hm : Measurable (fun z => f (lin a b z) * g (lin c d z)) :=
    (h.meas.comp (show Measurable (lin a b) by unfold lin; fun_prop)).mul
      (k.meas.comp (show Measurable (lin c d) by unfold lin; fun_prop))
  have hn : (a,b) ≠ (0,0) := by
    rintro hh
    simp only [Prod.mk.injEq] at hh
    simp [hh.1,hh.2] at he
  rw [transport _ hm (fun z => by
    rw [abs_mul]; exact (mul_le_mul (h.bound _) (k.bound _) (abs_nonneg _) zero_le_one).trans (by norm_num))
    (fun z m n => by rw [h.inv a b z m n,k.inv c d z m n]) u v]
  simp only [eq,integral_const_mul,rotate k c d u v e,integral_mul_const,uniform h hn]

#print axioms uniform
#print axioms independent
end
end GN53.Full.Torus

end AuditUniform

section AuditCondBox

namespace GN53.Full.Cond
noncomputable section
open MeasureTheory Project Finset
open scoped Classical

def unit : Measure ℝ := volume.restrict (Set.Ioc 0 1)
instance unit_prob : IsProbabilityMeasure unit where
  measure_univ := by simp [unit,Real.volume_Ioc]
def box : Measure (ℝ × ℝ) := unit.prod unit
instance box_prob : IsProbabilityMeasure box := by unfold box; infer_instance

lemma slide {f : ℝ → ℝ} (h : Function.Periodic f 1) (c : ℝ) :
    (∫ z, f (z+c) ∂unit) = ∫ z, f z ∂unit := by
  unfold unit
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add,add_comm 1 c] using h.intervalIntegral_add_eq c 0

lemma translate {f : ℝ × ℝ → ℝ} (hm : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1)
    (ha : ∀ y, Function.Periodic (fun x => f (x,y)) 1)
    (hd : ∀ x, Function.Periodic (fun y => f (x,y)) 1)
    (c d : ℝ) :
    (∫ z, f (z.1+c,z.2+d) ∂box) = ∫ z, f z ∂box := by
  have hi : Integrable f box := Integrable.of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall hb)
  have hi' : Integrable (fun z : ℝ × ℝ => f (z.1+c,z.2+d)) box :=
    Integrable.of_bound (hm.comp (by fun_prop : Measurable
      (fun z : ℝ × ℝ => (z.1+c,z.2+d)))).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z => hb _)
  have h : Function.Periodic (fun x => ∫ y, f (x,y) ∂unit) 1 := by
    intro x
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => ha y x)
  unfold box at *
  rw [integral_prod _ hi',integral_prod _ hi]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x => slide (hd (x+c)) d)).trans
    (slide h c)

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

lemma periodic_hits (w : Marks B R) (t : ℕ) (η : ℝ) (p : ℝ × ℝ) (a b : ℤ) :
    w.hits t η (p.1+a,p.2+b) = w.hits t η p := by
  funext i
  have e (y : ℝ) : Int.fract (w.raw (p.1+a,p.2+b) y) = Int.fract (w.raw p y) := by
    rw [show w.raw (p.1+a,p.2+b) y = w.raw p y + ((a*w.a y+b*w.b y:ℤ):ℝ) by
      simp only [Marks.raw,Int.cast_add,Int.cast_mul]; ring,Int.fract_add_intCast]
  unfold Marks.hits
  exact filter_congr fun y _ => by rw [e]

lemma measurable_hit (w : Marks B R) (t : ℕ) (η : ℝ) (i : ℕ) (x : ℝ) :
    MeasurableSet {p | x ∈ w.hits t η p i} := by
  have hf : Measurable (fun p => Int.fract (w.raw p x)) :=
    Measurable.fract (by unfold Marks.raw; fun_prop)
  by_cases hx : x ∈ w.pool i
  · simp only [Marks.hits,mem_filter,hx,true_and]
    exact (measurableSet_lt measurable_const hf).inter (measurableSet_le hf measurable_const)
  · simp [Marks.hits,hx]

lemma measurable_joint (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (i j : ℕ) :
    Measurable (jointInd w N μ t η x i j) := by
  have he (p : ℝ × ℝ) : (∑ y ∈ w.hits t η p j, Pick.edge (Adj N) x y) =
      ∑ y ∈ w.pool j, if y ∈ w.hits t η p j then Pick.edge (Adj N) x y else 0 := by
    rw [← sum_filter,show (w.pool j).filter (fun y => y ∈ w.hits t η p j) =
      w.hits t η p j by ext y; simp [Marks.hits]]
  have hf : Measurable (fun p => ∑ y ∈ w.hits t η p j, Pick.edge (Adj N) x y) := by
    simp_rw [he]
    exact Finset.measurable_fun_sum _ fun y _ =>
      Measurable.ite (measurable_hit w t η j y) measurable_const measurable_const
  exact Measurable.ite ((measurable_hit w t η i x).inter
    (measurableSet_lt measurable_const hf)) measurable_const measurable_const

#print axioms measurable_joint
#print axioms translate
end
end GN53.Full.Cond

end AuditCondBox

section AuditCross


namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Finset Project
open scoped Classical
set_option maxHeartbeats 1800000

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R} {x y η : ℝ}

def pulse (B t : ℕ) (η : ℝ) (i : ℕ) (r : ℝ) := ind (Cond.arc B t η i r)
lemma valid (B t : ℕ) (η : ℝ) (i : ℕ) : Test (pulse B t η i) := by
  refine ⟨?_,?_,?_⟩
  · have hf : Measurable (fun r : ℝ => Int.fract r) := measurable_fract
    exact Measurable.ite ((measurableSet_lt measurable_const hf).inter
      (measurableSet_le hf measurable_const)) measurable_const measurable_const
  · intro x
    unfold pulse ind
    split <;> simp
  · intro x n
    simp only [pulse,Cond.arc,Int.fract_add_intCast]

lemma emit (hx : x ∈ w.pool i) (t : ℕ) (η : ℝ) (z : ℝ × ℝ) :
    ind (x ∈ w.hits t η z i) = pulse B t η i (lin (w.a x) (w.b x) z) := by
  simp only [Marks.hits,mem_filter,hx,true_and]
  rfl

def err (w : Marks B R) (t : ℕ) (η : ℝ) (i _j : ℕ) (x y : ℝ) :=
  if w.a x * w.b y - w.b x * w.a y = 0 then width B t η i else 0

lemma hit_int (w : Marks B R) (t : ℕ) (η : ℝ) (i : ℕ) (x : ℝ) :
    Measurable (fun z => ind (x ∈ w.hits t η z i)) ∧
    ∀ z, |ind (x ∈ w.hits t η z i)| ≤ 1 := by
  refine ⟨Measurable.ite (Cond.measurable_hit _ _ _ _ _) measurable_const measurable_const,?_⟩
  intro z
  unfold ind
  split <;> simp

theorem correlation (hx : x ∈ w.pool i) (hy : y ∈ w.pool j)
    (wi : 0 ≤ width B t η i) (wj : 0 ≤ width B t η j)
    (px : (∫ z, ind (x ∈ w.hits t η z i) ∂square) = width B t η i)
    (py : (∫ z, ind (y ∈ w.hits t η z j) ∂square) = width B t η j) :
    (∫ z, ind (x ∈ w.hits t η z i) * ind (y ∈ w.hits t η z j) ∂square) ≤
      width B t η i * width B t η j + err w t η i j x y := by
  unfold err
  split
  next he =>
    obtain ⟨m,h⟩ := hit_int w t η i x
    obtain ⟨n,k⟩ := hit_int w t η j y
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg wi wj))
    rw [← px]
    refine integral_mono (integr (m.mul n) ?_) (integr m h) ?_
    · intro z
      rw [abs_mul]
      simpa using mul_le_mul (h z) (k z) (abs_nonneg _) zero_le_one
    · intro z
      simp only [ind]
      split_ifs <;> norm_num
  next he =>
    have nx : (w.a x,w.b x) ≠ (0,0) := by
      intro e
      simp only [Prod.mk.injEq] at e
      simp [e.1,e.2] at he
    have ny : (w.a y,w.b y) ≠ (0,0) := by
      intro e
      simp only [Prod.mk.injEq] at e
      simp [e.1,e.2] at he
    simp only [emit hx t η,emit hy t η,add_zero] at px py ⊢
    rw [uniform (valid _ _ _ _) nx] at px
    rw [uniform (valid _ _ _ _) ny] at py
    rw [independent (valid _ _ _ _) (valid _ _ _ _) he,px,py]
#print axioms correlation
end
end GN53.Full.Torus

end AuditCross

section AuditProjectPair

namespace GN53.Full.Project
noncomputable section
open Finset Pick Pick.Sharp
open scoped Classical
set_option maxHeartbeats 1500000

variable {Ω : Type*} (p : Avg Ω)

lemma restricted {S T : Finset ℝ} (h : S ⊆ T) (f : ℝ → ℝ) :
    ∑ x ∈ S, f x = ∑ x ∈ T, f x * ind (x ∈ S) := by
  have hf : T.filter (fun x => x ∈ S) = S := by
    ext x
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun hx => h hx
  simp only [ind,mul_ite,mul_one,mul_zero,← sum_filter,hf]

lemma first {S : Finset ℝ} {U : Ω → Finset ℝ} {a : ℝ}
    (sub : ∀ w, U w ⊆ S)
    (hit : ∀ x ∈ S, p.E (fun w => ind (x ∈ U w)) = a) :
    p.E (fun w => ((U w).card:ℝ)) = S.card*a := by
  have h (w : Ω) : ((U w).card:ℝ) = ∑ x ∈ S, ind (x ∈ U w) := by
    simpa using restricted (sub w) (fun _ => 1)
  simp only [h]
  rw [p.sum S (fun x w => ind (x ∈ U w)),sum_congr rfl hit,sum_const,nsmul_eq_mul]

def pairs (c : ℝ → ℝ → ℝ) (S T : Finset ℝ) := ∑ x ∈ S, ∑ y ∈ T, c x y

lemma pairs_one (S T : Finset ℝ) :
    pairs (fun _ _ => 1) S T = S.card * (T.card:ℝ) := by simp [pairs]

lemma pairs_eq {S T U W : Finset ℝ} (hu : U ⊆ S) (hw : W ⊆ T) (c : ℝ → ℝ → ℝ) :
    pairs c U W = ∑ x ∈ S, ∑ y ∈ T, c x y * (ind (x ∈ U) * ind (y ∈ W)) := by
  unfold pairs
  rw [restricted hu]
  refine sum_congr rfl fun x _ => ?_
  rw [restricted hw,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

variable {S T : Finset ℝ} {U W : Ω → Finset ℝ} {a b : ℝ} {k : ℝ → ℝ → ℝ}

lemma pair_bound (hu : ∀ w, U w ⊆ S) (hw : ∀ w, W w ⊆ T)
    (c : ℝ → ℝ → ℝ) (hc : ∀ x y, 0 ≤ c x y ∧ c x y ≤ 1)
    (hk : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ k x y)
    (corr : ∀ x ∈ S, ∀ y ∈ T,
       p.E (fun w => ind (x ∈ U w) * ind (y ∈ W w)) ≤ a*b + k x y) :
    p.E (fun w => pairs c (U w) (W w)) ≤ a*b * pairs c S T + pairs k S T := by
  have eq (w : Ω) := pairs_eq (hu w) (hw w) c
  simp only [eq]
  rw [p.sum S (fun x w => ∑ y ∈ T, c x y * (ind (x ∈ U w) * ind (y ∈ W w)))]
  unfold pairs
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  rw [p.sum T (fun y w => c x y * (ind (x ∈ U w) * ind (y ∈ W w))),
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  rw [p.mul]
  refine (mul_le_mul_of_nonneg_left (corr x hx y hy) (hc x y).1).trans ?_
  rw [mul_add,mul_comm (c x y) (a*b)]
  exact add_le_add le_rfl (mul_le_of_le_one_left (hk x hx y hy) (hc x y).2)

lemma variance (hu : ∀ w, U w ⊆ S)
    (hit : ∀ x ∈ S, p.E (fun w => ind (x ∈ U w)) = a)
    (hk : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ k x y)
    (corr : ∀ x ∈ S, ∀ y ∈ S,
       p.E (fun w => ind (x ∈ U w) * ind (y ∈ U w)) ≤ a*a + k x y) :
    p.E (fun w => (((U w).card:ℝ)-S.card*a)^2) ≤ pairs k S S := by
  have h := pair_bound p hu hu (fun _ _ => 1) (by intros; norm_num) hk corr
  simp only [pairs_one] at h
  have eq (w : Ω) : (((U w).card:ℝ)-S.card*a)^2 =
      (U w).card * ((U w).card:ℝ) + (-(2*S.card*a)) * (U w).card + (S.card*a)^2 := by ring
  simp only [eq,p.add,p.mul,p.const,first p hu hit]
  linarith

lemma edges {N : ℝ → Finset ℝ} (hu : ∀ w, U w ⊆ S) (hw : ∀ w, W w ⊆ T)
    (hk : ∀ x ∈ S, ∀ y ∈ T, 0 ≤ k x y)
    (corr : ∀ x ∈ S, ∀ y ∈ T,
       p.E (fun w => ind (x ∈ U w) * ind (y ∈ W w)) ≤ a*b + k x y) :
    p.E (fun w => Pick.count (Adj N) (U w) (W w)) ≤
      a*b * Pick.count (Adj N) S T + pairs k S T := by
  exact pair_bound p hu hw (edge (Adj N)) (by
    intro x y; unfold edge; split <;> norm_num) hk corr

#print axioms variance
#print axioms edges

end
end GN53.Full.Project

end AuditProjectPair

section AuditProjectLaw


namespace GN53.Full.Project
noncomputable section
open MeasureTheory Finset
open scoped Classical
set_option maxHeartbeats 1800000

variable {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- Choose one actual sample per realized pattern. All functions on samples
are integrable after this replacement, even if the original law is nonatomic. -/
theorem finite_law {ι : Type*} [Finite ι] (event : ι → Ω → Prop)
    (hm : ∀ i, MeasurableSet {w | event i w}) :
    ∃ p : Avg Ω, ∀ f : Ω → ℝ,
      (∀ w z, (∀ i, event i w ↔ event i z) → f w = f z) →
      p.E f = ∫ w, f w ∂ν := by
  let code : Ω → ι → Bool := fun w i => if event i w then true else false
  have hc : Measurable code := by
    apply Measurable.of_eval
    intro i
    exact Measurable.ite (hm i) measurable_const measurable_const
  let rep := Function.invFun code
  have hs (w : Ω) : code (rep (code w)) = code w :=
    Function.invFun_eq ⟨w,rfl⟩
  have hi (f : Ω → ℝ) : Integrable (fun w => f (rep (code w))) ν :=
    ((SimpleFunc.ofFinite (f ∘ rep)).comp code hc).integrable_of_isFiniteMeasure
  let E : (Ω → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ w, f (rep (code w)) ∂ν
    map_add' := fun f g => integral_add (hi f) (hi g)
    map_smul' := fun c f => by
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,integral_const_mul] }
  have he {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) : E f ≤ E g :=
    integral_mono (hi f) (hi g) (fun w => h _)
  have hk (c : ℝ) : E (fun _ => c) = c := by
    change (∫ _ : Ω, c ∂ν) = c
    simp
  refine ⟨⟨E,he,hk⟩,?_⟩
  intro f hf
  change (∫ w, f (rep (code w)) ∂ν) = _
  apply integral_congr_ae
  filter_upwards with w
  apply hf
  intro i
  have h := congrFun (hs w) i
  by_cases e : event i w <;> simp [code,e] at h ⊢ <;> exact h
#print axioms finite_law

theorem projection_law {t : ℕ} {R P : Finset ℝ} {V : Ω → ℕ → Finset ℝ}
    {bad : ℝ → Ω → Prop} (sub : ∀ w, ∀ i < t, V w i ⊆ R)
    (hm : ∀ i < t, ∀ x ∈ R, MeasurableSet {w | x ∈ V w i})
    (hb : ∀ s ∈ P, MeasurableSet {w | bad s w}) :
    ∃ p : Avg Ω, ∀ f : Ω → ℝ,
      (∀ w z, (∀ i < t, V w i = V z i) → (∀ s ∈ P, bad s w ↔ bad s z) → f w = f z) →
      p.E f = ∫ w, f w ∂ν := by
  let ev : (Fin t × ↥R) ⊕ ↥P → Ω → Prop :=
    Sum.elim (fun a w => a.2.val ∈ V w a.1.val) (fun s => bad s.val)
  have hme : ∀ a, MeasurableSet {w | ev a w} := by
    rintro (⟨i,x⟩|s)
    · exact hm i i.isLt x x.property
    · exact hb s s.property
  obtain ⟨p,hp⟩ := finite_law ν ev hme
  refine ⟨p,fun f h => hp f ?_⟩
  intro w z hz
  apply h w z _ (fun s hs => hz (.inr ⟨s,hs⟩))
  intro i hi
  ext x
  by_cases hx : x ∈ R
  · exact hz (.inl (⟨i,hi⟩,⟨x,hx⟩))
  exact iff_of_false (mt (@sub w i hi x) hx) (mt (@sub z i hi x) hx)
#print axioms projection_law

end
end GN53.Full.Project

end AuditProjectLaw

section AuditAssemble


namespace GN53.Full
noncomputable section
open Finset Project
set_option maxHeartbeats 2000000

def eps (B F : ℕ) : ℝ := 1/(16*(2*(B:ℝ)+1)^F)
lemma eps_pos (B F : ℕ) : 0 < eps B F := by unfold eps; positivity
lemma eps_small (B F : ℕ) : eps B F ≤ 1 := by
  have : (1:ℝ) ≤ (2*(B:ℝ)+1)^F := one_le_pow₀ (by simp)
  unfold eps
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma offset_cost {B F : ℕ} {P : Finset ℝ} (hp : P.card ≤ (2*B+1)^F) :
    P.card * (2*eps B F) ≤ 1/8 := by
  have ht : (P.card:ℝ) ≤ (2*(B:ℝ)+1)^F := by exact_mod_cast hp
  unfold eps
  field_simp
  linarith

variable {B t F : ℕ} {R P : Finset ℝ} {N : ℝ → Finset ℝ}

def Marks.mean (w : Marks B R) (F t i : ℕ) :=
  ((w.pool i).card:ℝ)*width B t (eps B F) i

/-- A finite list of moment inequalities on one common law of the two phases. -/
structure Moments (N : ℝ → Finset ℝ) (P : Finset ℝ) (F t : ℕ) (w : Marks B R) where
  p : Avg (ℝ × ℝ)
  v : ℕ → ℝ
  e : ℕ → ℕ → ℝ
  L : ℕ
  q : ℝ
  cut : L ≤ t
  hq : 0 ≤ q
  mass : ∀ i < t, 0 < (w.pool i).card
  off : ∀ s ∈ P, p.E (fun ω => ind (w.bad (eps B F) s ω)) ≤ 2*eps B F
  var : ∀ i < t, p.E (fun ω =>
      (((w.hits t (eps B F) ω i).card:ℝ)-w.mean F t i)^2) ≤ v i
  edges : ∀ j < L, ∀ i < j, p.E (fun ω =>
    Pick.count (Adj N) (w.hits t (eps B F) ω i) (w.hits t (eps B F) ω j)) ≤ e i j
  joint : ∀ i < t, ∀ x ∈ w.pool i, ∀ j < t, L ≤ j → i < j →
      p.E (fun ω => ind (x ∈ w.hits t (eps B F) ω i ∧
        overload N (w.hits t (eps B F)) (w.mean F t) t x j ω)) ≤ width B t (eps B F) i*q
  cost : budget (w.mean F t) v e L t q < 7/8

theorem of_moments (hb : 1 ≤ B) (ht : 4 ≤ t) (hp : P.card ≤ (2*B+1)^F)
    {w : Marks B R} (law : Moments N P F t w) :
    Nonempty (Pools B t N R P) := by
  have hB : (0:ℝ) < B := by exact_mod_cast hb
  have hw (i : ℕ) : 0 < width B t (eps B F) i := by
    have := eps_pos B F
    unfold width
    positivity
  apply pools_of_moments law.p (V := w.hits t (eps B F))
    (μ:=w.mean F t) (bad:=w.bad (eps B F)) ht law.cut ?_ ?_
    (w.frame hb (eps_pos B F) (eps_small B F)) law.off law.var
    (q:=law.q) ?_ law.edges
  · linarith only [law.cost,offset_cost hp]
  · intro i hi
    exact mul_pos (by exact_mod_cast law.mass i hi) (hw i)
  · intro ω i _ x hx
    exact w.inside i (mem_filter.mp hx).1
  · intro i hi
    exact drop_bound law.p (A:=w.pool) (δ:=width B t (eps B F))
      (fun _ => filter_subset _ _) rfl (mul_nonneg (hw i).le law.hq) (law.joint i hi)

def MomentSupply (B : ℕ) := ∀ F : ℕ, ∃ K t₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ), Instance Q N D →
    ∀ R ⊆ Q, ∀ P : Finset ℝ, P.card ≤ (2*B+1)^F →
    ∀ t ≥ t₀, K*(B+1)^t ≤ R.card → Room t D R.card →
      ∃ w : Marks B R, Nonempty (Moments N P F t w)

theorem supply_of_moments (hb : 1 ≤ B) (h : MomentSupply B) : Supply B := by
  intro f
  obtain ⟨K,t₀,hK,h⟩ := h f
  refine ⟨K,max 4 t₀,hK,?_⟩
  intro Q N D ins R hR P hP t ht hm hr
  obtain ⟨w,⟨law⟩⟩ := h Q N D ins R hR P hP t (le_of_max_le_right ht) hm hr
  exact of_moments hb (le_of_max_le_left ht) hP law

theorem full_of_moments (hb : 1 ≤ B) (C : ℕ) (h : MomentSupply B) :
    Reduction B C := chain hb C (supply_of_moments hb h)

#print axioms full_of_moments
end
end GN53.Full

end AuditAssemble

section AuditProjectIntegral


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

end AuditProjectIntegral

section AuditProjectOffset


namespace GN53.Full.Project
noncomputable section
open MeasureTheory Torus
open scoped Classical
set_option maxHeartbeats 2000000

lemma dot_uniform (a b : ℤ) (hn : (a,b) ≠ (0,0)) (f : ℝ → ℝ)
    (hm : Measurable f) (hb : ∀ z, |f z| ≤ 1) (hp : Function.Periodic f 1) :
    (∫ z, f (z.1*a+z.2*b) ∂square) = ∫ x, f x ∂Torus.unit := by
  obtain ⟨c,d,hcd⟩ : ∃ c d : ℝ, c*a+d*b = 1 := by
    by_cases h : a = 0
    · have h' : b ≠ 0 := fun e => hn (by simp [h,e])
      exact ⟨0,(b:ℝ)⁻¹,by simp [h']⟩
    exact ⟨(a:ℝ)⁻¹,0,by simp [h]⟩
  let g := fun z : ℝ × ℝ => f (z.1*a+z.2*b)
  have hg : Measurable g := hm.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1*a+z.2*b))
  have ha (u v : ℝ) : g (u+1,v) = g (u,v) := by
    change f ((u+1)*a+v*b) = f (u*a+v*b)
    rw [show (u+1)*a+v*b = u*a+v*b+(a:ℝ) by ring]
    simpa using (hp.zsmul a) (u*a+v*b)
  have he (u v : ℝ) : g (u,v+1) = g (u,v) := by
    change f (u*a+(v+1)*b) = f (u*a+v*b)
    rw [show u*a+(v+1)*b = u*a+v*b+(b:ℝ) by ring]
    simpa using (hp.zsmul b) (u*a+v*b)
  have h1 (l : ℝ) : (∫ z, f (l+(z.1*a+z.2*b)) ∂square) = ∫ z, g z ∂square := by
    refine Eq.trans ?_ (move g hg (fun _ => hb _) ha he (l*c) (l*d))
    apply integral_congr_ae
    filter_upwards with z
    unfold g
    congr 1
    linear_combination -l * hcd
  have hi : Integrable (fun z : ℝ × (ℝ × ℝ) => f (z.1+(z.2.1*a+z.2.2*b)))
      (Torus.unit.prod square) := integr (hm.comp (by fun_prop :
        Measurable (fun z : ℝ × (ℝ × ℝ) => z.1+(z.2.1*a+z.2.2*b)))) (fun _ => hb _)
  have sw : (∫ l, (∫ z, f (l+(z.1*a+z.2*b)) ∂square) ∂Torus.unit) =
      ∫ z, (∫ l, f (l+(z.1*a+z.2*b)) ∂Torus.unit) ∂square :=
    integral_integral_swap hi
  simp only [h1,translate f hp] at sw
  simpa [g] using sw

def near (η r : ℝ) := ind (∃ n : ℤ, |r+n| < η)

lemma near_period (η : ℝ) : Function.Periodic (near η) 1 := by
  intro r
  unfold near
  congr 1
  apply propext
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,by push_cast; rwa [show r+((n:ℝ)+1) = r+1+n by ring]⟩
  · rintro ⟨n,h⟩
    exact ⟨n-1,by push_cast; rwa [show r+1+((n:ℝ)-1) = r+n by ring]⟩

lemma near_meas (η : ℝ) : Measurable (near η) := by
  unfold near ind
  refine Measurable.ite ?_ measurable_const measurable_const
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro n
  apply measurableSet_lt _ measurable_const
  fun_prop

lemma near_le (η r : ℝ) : |near η r| ≤ 1 := by unfold near ind; split <;> norm_num

lemma near_int {η : ℝ} (hη : 0 ≤ η) (hu : 2*η ≤ 1) :
    (∫ x, near η x ∂Torus.unit) ≤ 2*η := by
  have h := (near_period η).intervalIntegral_add_eq (-η) 0
  rw [intervalIntegral.integral_of_le (by linarith : -η ≤ -η+1),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 0+1),zero_add] at h
  unfold Torus.unit
  rw [← h]
  let S := Set.Ioc (-η) (-η+1)
  let T := Set.Ioc (-η) η
  have hs : T ⊆ S := Set.Ioc_subset_Ioc_right (by linarith)
  have hi : Integrable (near η) (volume.restrict S) := integr (near_meas η) (near_le η)
  have hi' : Integrable (T.indicator (fun _ => (1:ℝ))) (volume.restrict S) :=
    (integrable_const _).indicator measurableSet_Ioc
  have ub : (∫ x in S, T.indicator (fun _ => (1:ℝ)) x) = 2*η := by
    rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hs]
    simp [T,Real.volume_real_Ioc, max_eq_left (by linarith : 0 ≤ η + η)]
    linarith
  apply le_trans _ ub.le
  apply integral_mono_ae hi hi'
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet S)] with x hx
  obtain ⟨hx1,hx2⟩ := hx
  unfold near ind
  split
  · rename_i h
    obtain ⟨n,hn⟩ := h
    have a := (abs_lt.mp hn).1
    have b := (abs_lt.mp hn).2
    have n1 : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have n2 : n < (1:ℤ) := by exact_mod_cast (show (n:ℝ) < 1 by linarith)
    have e : n = 0 := by omega
    rw [e,Int.cast_zero,add_zero] at b
    rw [Set.indicator_of_mem (show x ∈ T from ⟨hx1,b.le⟩)]
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem risk_square {η : ℝ} (hη : 0 ≤ η) (hu : 2*η ≤ 1)
    (a b : ℤ) (hn : (a,b) ≠ (0,0)) : risk square η a b ≤ 2*η :=
  (dot_uniform a b hn (near η) (near_meas η) (near_le η) (near_period η)).le.trans
    (near_int hη hu)

theorem risk_eps (B F : ℕ) (a b : ℤ) (hn : (a,b) ≠ (0,0)) :
    risk square (eps B F) a b ≤ 2*eps B F := by
  apply risk_square (eps_pos B F).le _ a b hn
  have : (1:ℝ) ≤ (2*(B:ℝ)+1)^F := one_le_pow₀ (by simp)
  unfold eps
  field_simp
  linarith

#print axioms risk_eps

variable {B t F L : ℕ} {R P : Finset ℝ} (w : Marks B R)
    {N : ℝ → Finset ℝ} {q : ℝ}

theorem square_pools (hb : 1 ≤ B) (ht : 4 ≤ t) (hp : P.card ≤ (2*B+1)^F)
    (cut : L ≤ t) (hq : 0 ≤ q) (mass : ∀ i < t, 0 < (w.pool i).card)
    (hit : ∀ i < t, ∀ x ∈ w.pool i,
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) ∂square) = width B t (eps B F) i)
    (k : ℕ → ℕ → ℝ → ℝ → ℝ)
    (nn : ∀ i j x y, 0 ≤ k i j x y)
    (corr : ∀ j < t, ∀ i, (i = j ∨ i < j ∧ j < L) →
      ∀ x ∈ w.pool i, ∀ y ∈ w.pool j,
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) * ind (y ∈ w.hits t (eps B F) z j) ∂square) ≤
        width B t (eps B F) i * width B t (eps B F) j + k i j x y)
    (joint : ∀ i < t, ∀ x ∈ w.pool i, ∀ j < t, L ≤ j → i < j →
      (∫ z, ind (x ∈ w.hits t (eps B F) z i ∧
        overload N (w.hits t (eps B F)) (w.mean F t) t x j z) ∂square) ≤ width B t (eps B F) i*q)
    (small : budget (w.mean F t) (fun i => pairs (k i i) (w.pool i) (w.pool i))
      (costs w F t N k) L t q < 7/8) :
    Nonempty (Pools B t N R P) := by
  exact of_integrals w square hb ht hp cut hq mass (risk_eps B F) hit k nn corr joint small

#print axioms square_pools

end
end GN53.Full.Project

end AuditProjectOffset

section AuditCondLaw

namespace GN53.Full.Cond
noncomputable section
open MeasureTheory Project Finset
open scoped Classical

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

lemma periodic_event (w : Marks B R) (N : ℝ → Finset ℝ) (μ : ℕ → ℝ)
    (t : ℕ) (η x : ℝ) (i j : ℕ) (p : ℝ × ℝ) (a b : ℤ) :
    jointInd w N μ t η x i j (p.1+a,p.2+b) = jointInd w N μ t η x i j p := by
  unfold jointInd overload
  rw [periodic_hits]

theorem joint_integral [IsProbabilityMeasure ν] (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (h : Input w N μ t η x j ν W q)
    (hit : (∫ z, ind (x ∈ w.hits t η z i) ∂box) = width B t η i) :
    (∫ z, ind (x ∈ w.hits t η z i ∧ overload N (w.hits t η) μ t x j z) ∂box) ≤
      width B t η i * q := by
  let f := jointInd w N μ t η x i j
  have hm : Measurable f := measurable_joint _ _ _ _ _ _ _ _
  have hb (p) : ‖f p‖ ≤ 1 := by unfold f jointInd ind; split <;> simp
  have h1 (v : ℝ) : Function.Periodic (fun u => f (u,v)) 1 := by
    intro u
    simpa [f] using periodic_event w N μ t η x i j (u,v) 1 0
  have h2 (u : ℝ) : Function.Periodic (fun v => f (u,v)) 1 := by
    intro v
    simpa [f] using periodic_event w N μ t η x i j (u,v) 0 1
  let k := fun (z : ℝ × ℝ) (l : ℝ) => f (shift w.a w.b x z l)
  have hint : Integrable (Function.uncurry k) (box.prod ν) := by
    have hk : Measurable (Function.uncurry k) :=
      hm.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => shift w.a w.b x z.1 z.2)
        by unfold shift; fun_prop)
    exact Integrable.of_bound hk.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => hb _)
  have hall (l : ℝ) : (∫ z, k z l ∂box) = ∫ z, f z ∂box := by
    simpa only [k,shift,sub_eq_add_neg] using translate hm hb h1 h2 (-(l*w.b x)) (l*w.a x)
  have law : (∫ z, ∫ l, k z l ∂ν ∂box) = ∫ z, f z ∂box := by
    rw [integral_integral_swap hint]
    simp [hall]
  have hs : Integrable (fun z => ind (x ∈ w.hits t η z i)) box := by
    have hme : Measurable (fun z => ind (x ∈ w.hits t η z i)) :=
      Measurable.ite (measurable_hit _ _ _ _ _) measurable_const measurable_const
    apply Integrable.of_bound hme.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun z => by unfold ind; split <;> simp
  change (∫ z, f z ∂box) ≤ _
  rw [← law,← hit,mul_comm,← integral_const_mul]
  exact integral_mono hint.integral_prod_left (hs.const_mul q) (fiber g hB ht hi hx h)

#print axioms joint_integral
end
end GN53.Full.Cond

end AuditCondLaw

section AuditCondHit

namespace GN53.Full.Cond
noncomputable section
open MeasureTheory Project Finset
open scoped Classical
set_option maxHeartbeats 1800000

lemma arc_mass {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) (d : ℝ) :
    (∫ l, ind (a < Int.fract (l+d) ∧ Int.fract (l+d) ≤ b) ∂unit) = b-a := by
  let f := fun l => ind (a < Int.fract l ∧ Int.fract l ≤ b)
  have hp : Function.Periodic f 1 := fun l => by simp [f]
  rw [slide hp d]
  unfold unit
  rw [← integral_Ico_eq_integral_Ioc]
  have hs : Set.Ioc a b ⊆ Set.Ico (0:ℝ) 1 := fun _ hx =>
    ⟨ha.trans hx.1.le, hx.2.trans_lt hb⟩
  calc
    _ = ∫ l in Set.Ico (0:ℝ) 1, (Set.Ioc a b).indicator (fun _ => (1:ℝ)) l := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro l hl
      simp only [f,Int.fract_eq_self.mpr hl,Set.indicator,Set.mem_Ioc,ind]

    _ = b-a := by
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hs]
      simp [Real.volume_real_Ioc,hab]

variable {B t i j : ℕ} {R : Finset ℝ} {w : Marks B R}
    {η x W q : ℝ} {N : ℝ → Finset ℝ} {μ : ℕ → ℝ} {ν : Measure ℝ}

lemma hit_mass (hx : x ∈ w.pool i) (hn : w.a x ≠ 0)
    (ha : 0 ≤ B * (∑ k ∈ range i, target B t η k))
    (hd : 0 ≤ width B t η i) (hb : target B t η i < 1) :
    (∫ z, ind (x ∈ w.hits t η z i) ∂box) = width B t η i := by
  let f := fun z => ind (x ∈ w.hits t η z i)
  have hm : Measurable f :=
    Measurable.ite (measurable_hit _ _ _ _ _) measurable_const measurable_const
  have h1 (v : ℝ) : Function.Periodic (fun u => f (u,v)) 1 := by
    intro u
    have e := periodic_hits w t η (u,v) 1 0
    simp only [Int.cast_one,Int.cast_zero,add_zero] at e
    simp only [f,e]
  have h2 (u : ℝ) : Function.Periodic (fun v => f (u,v)) 1 := by
    intro v
    have e := periodic_hits w t η (u,v) 0 1
    simp only [Int.cast_one,Int.cast_zero,add_zero] at e
    simp only [f,e]
  have hnorm (p) : ‖f p‖ ≤ 1 := by unfold f ind; split <;> simp
  let k := fun (z : ℝ × ℝ) (l : ℝ) => f (z.1+l/w.a x,z.2+0)
  have hint : Integrable (Function.uncurry k) (box.prod unit) := by
    have hk : Measurable (Function.uncurry k) :=
      hm.comp (show Measurable (fun z : (ℝ × ℝ) × ℝ => (z.1.1+z.2/w.a x,z.1.2+0))
        by fun_prop)
    exact Integrable.of_bound hk.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z => hnorm _)
  have hall (l : ℝ) : (∫ z, k z l ∂box) = ∫ z, f z ∂box :=
    translate hm hnorm h1 h2 _ _
  have hline (z : ℝ × ℝ) : (∫ l, k z l ∂unit) = width B t η i := by
    have er (l : ℝ) : w.raw (z.1+l/w.a x,z.2+0) x = l + w.raw z x := by
      unfold Marks.raw
      simp only [add_mul,div_mul_cancel₀ _ (show (w.a x:ℝ) ≠ 0 by exact_mod_cast hn)]
      ring
    have hab : B * (∑ k ∈ range i, target B t η k) ≤ target B t η i := by
      rw [target_step B t η i]
      exact le_add_of_nonneg_right hd
    simp only [k,f,Marks.hits,mem_filter,hx,true_and,er]
    rw [arc_mass ha hab hb, target_step B t η i]
    ring
  have e := integral_integral_swap hint
  change (∫ z, ∫ l, k z l ∂unit ∂box) = ∫ l, ∫ z, k z l ∂box ∂unit at e
  simp only [hline,hall] at e
  simpa [f] using e.symm

lemma Geometry.hit (g : Geometry w t) (hB : 1 ≤ B) (hi : i < t)
    (hx : x ∈ w.pool i) (he : 0 < η) (hs : η ≤ 1) :
    (∫ z, ind (x ∈ w.hits t η z i) ∂box) = width B t η i := by
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : (0:ℝ) < B := by linarith
  have hd (k : ℕ) : 0 ≤ width B t η k := by unfold width; positivity
  have hn (k : ℕ) : 0 ≤ acc B t η k := by
    induction k with
    | zero => simp [acc]
    | succ k ih => rw [acc]; exact add_nonneg (by positivity) (hd k)
  have hp (k : ℕ) : 0 ≤ target B t η k :=
    add_nonneg (mul_nonneg hb0.le (hn k)) (hd k)
  have hl := single_le_sum (f := target B t η) (fun k _ => hp k) (mem_range.mpr hi)
  have hu := target_total hB t he
  have htop : target B t η i < 1 := by nlinarith [hp i]
  refine hit_mass hx ?_ (mul_nonneg hb0.le (sum_nonneg fun k _ => hp k)) (hd i) htop
  obtain ⟨X,hX,h⟩ := g.band
  have h1 := (h x (w.inside i hx)).1
  have h2 := g.slope
  have h3 : 1 ≤ w.u * x := by nlinarith
  have h4 : radius B i ≤ 1/2 := by
    unfold radius
    have hl' : (4:ℝ) ≤ 4*B*((i:ℝ)+1) := by nlinarith
    have hh : (4:ℝ) ≤ 4*B*((i:ℝ)+1)*((i:ℝ)+2) := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h5 := (abs_le.mp (w.ha i x hx)).1
  intro ez
  rw [ez,Int.cast_zero] at h5
  linarith

theorem joint_box [IsProbabilityMeasure ν] (g : Geometry w t) (hB : 1 ≤ B) (ht : 4 ≤ t)
    (hi : i < t) (hx : x ∈ w.pool i) (he : 0 < η) (hs : η ≤ 1)
    (h : Input w N μ t η x j ν W q) :
    (∫ z, ind (x ∈ w.hits t η z i ∧ overload N (w.hits t η) μ t x j z) ∂box) ≤
      width B t η i * q :=
  joint_integral g hB ht hi hx h (g.hit hB hi hx he hs)

#print axioms Geometry.hit
#print axioms joint_box
end
end GN53.Full.Cond

end AuditCondHit

section AuditFreq


open Finset MeasureTheory
namespace GN53.Full.Freq
noncomputable section

/-- Real parameters in manuscript order. N bounds the number of terms,
M is the block cap and h bounds each signed multiplicity. -/
def covBudget (N M h δ D : ℝ) : ℝ := (N / M + 2*h) * δ * N * D

def kernel (a b : ℕ) : ℝ := (a.gcd b : ℝ) / max (a:ℝ) (b:ℝ)

def Bound (M : ℕ) (D : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) → s.card ≤ M →
    ∑ a ∈ s, ∑ b ∈ s, kernel a b ≤ s.card * D

def Sharp (M : ℕ) (D : ℝ) : Prop :=
  ∀ s : Finset ℕ, (∀ a ∈ s, 0 < a) → s.card ≤ M →
    ∑ a ∈ s, ∑ b ∈ s, (a.gcd b : ℝ) / Real.sqrt ((a:ℝ)*b) ≤ s.card * D

lemma Sharp.bound {M : ℕ} {D : ℝ} (H : Sharp M D) : Bound M D := by
  intro s hs hc
  refine le_trans (sum_le_sum fun a ha => sum_le_sum fun b hb => ?_) (H s hs hc)
  have pa := hs a ha
  have pb := hs b hb
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  rw [sq]
  exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (by positivity) (by positivity)

variable {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s : Finset ι} {f : ι → ℕ} {Z : ι → Ω → ℝ} {M : ℕ} {δ D : ℝ}

lemma block (H : Bound M D) (hd : 0 ≤ δ)
    (hp : ∀ i ∈ s, 0 < f i) (hc : s.card ≤ M) (hi : Set.InjOn f s)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ)
    (hcov : ∀ i ∈ s, ∀ j ∈ s, (∫ w, Z i w * Z j w ∂μ) ≤ δ * kernel (f i) (f j)) :
    (∫ w, (∑ i ∈ s, Z i w)^2 ∂μ) ≤ δ * (s.card * D) := by
  have h := H (s.image f) (by simpa using hp) (card_image_le.trans hc)
  rw [card_image_of_injOn hi, sum_image hi] at h
  simp only [sum_image hi] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hd)
  simp only [sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun i hi' => integrable_finsetSum _ (hint i hi'))]
  refine sum_le_sum fun i hi' => ?_
  rw [integral_finsetSum _ (hint i hi')]
  exact sum_le_sum (hcov i hi')


lemma sq_int (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ) :
    Integrable (fun w => (∑ i ∈ s, Z i w)^2) μ := by
  simp only [sq, sum_mul]
  simp only [mul_sum]
  exact integrable_finsetSum _ fun i hi => integrable_finsetSum _ (hint i hi)

lemma combine {k : ℕ} {g : ι → ℕ} (hg : ∀ i ∈ s, g i ∈ range k)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ)
    (h : ∀ r ∈ range k, (∫ w, (∑ i ∈ s with g i = r, Z i w)^2 ∂μ) ≤
      δ * (((s.filter fun i => g i = r).card : ℝ) * D)) :
    (∫ w, (∑ i ∈ s, Z i w)^2 ∂μ) ≤ (k:ℝ) * (δ * (s.card * D)) := by
  have hI : ∀ r ∈ range k, Integrable (fun w => (∑ i ∈ s with g i = r, Z i w)^2) μ :=
    fun _ _ => sq_int fun i hi j hj => hint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
  have hp (w : Ω) : (∑ i ∈ s, Z i w)^2 ≤
      (k:ℝ) * ∑ r ∈ range k, (∑ i ∈ s with g i = r, Z i w)^2 := by
    have ht := sq_sum_le_card_mul_sum_sq (s := range k)
      (f := fun r => ∑ i ∈ s with g i = r, Z i w)
    rw [card_range, sum_fiberwise_of_maps_to hg] at ht
    exact ht
  refine (integral_mono (sq_int hint) ((integrable_finsetSum _ hI).const_mul (k:ℝ)) hp).trans ?_
  rw [integral_const_mul, integral_finsetSum _ hI]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum, ← sum_mul, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise hg]

#print axioms combine
#print axioms block
/-- Greedy colouring. Full colours and colours that already contain the same
absolute frequency are the only obstructions. -/
lemma colours {H N : ℕ} (hM : 0 < M) (hs : s.card ≤ N)
    (hm : ∀ a, (s.filter fun i => f i = a).card ≤ H) :
    ∃ g : ι → ℕ, (∀ i ∈ s, g i ∈ range (N / M + H)) ∧
      ∀ r ∈ range (N / M + H), (s.filter fun i => g i = r).card ≤ M ∧
        Set.InjOn f ↑(s.filter fun i => g i = r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert x s hx ih =>
    rw [card_insert_of_notMem hx] at hs
    obtain ⟨g,hg,hgood⟩ := ih (by omega) (fun a => le_trans
      (card_le_card (filter_subset_filter _ (subset_insert x s))) (hm a))
    let t := range (N / M + H)
    let full := t.filter fun r => M ≤ (s.filter fun i => g i = r).card
    let used := (s.filter fun i => f i = f x).image g
    have hu : used.card < H := by
      have h := hm (f x)
      rw [filter_insert, ite_eq_left rfl, card_insert_of_notMem (by simp [hx])] at h
      exact lt_of_le_of_lt card_image_le h
    have hfull : full.card ≤ N / M := by
      apply (Nat.le_div_iff_mul_le hM).mpr
      calc
        _ = ∑ _r ∈ full, M := by simp
        _ ≤ ∑ r ∈ full, (s.filter fun i => g i = r).card :=
          sum_le_sum fun r hr => (mem_filter.mp hr).2
        _ ≤ s.card := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le _ _
        _ ≤ N := by omega
    have hlt : (full ∪ used).card < t.card := by
      rw [show t.card = N / M + H from card_range _]
      exact lt_of_le_of_lt (card_union_le _ _) (by omega)
    obtain ⟨r,hr,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
    rw [mem_union, not_or] at hn
    have hcap : (s.filter fun i => g i = r).card < M :=
      lt_of_not_ge fun h => hn.1 (mem_filter.mpr ⟨hr,h⟩)
    have hf : ∀ y ∈ s.filter (fun i => g i = r), f x ≠ f y := by
      intro y hy he
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact hn.2 (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,he.symm⟩,hy'⟩)
    let g' := Function.update g x r
    refine ⟨g', ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · simpa [g',t] using hr
      · have hne : y ≠ x := by rintro rfl; contradiction
        simpa [g',hne] using hg y hy
    intro j hj
    have he : (s.filter fun i => g' i = j) = (s.filter fun i => g i = j) := by
      apply filter_congr
      intro y hy
      have hne : y ≠ x := by rintro rfl; contradiction
      simp [g',hne]
    rw [filter_insert, he, show g' x = r from Function.update_self ..]
    split
    · rename_i heq
      subst j
      refine ⟨le_trans (card_insert_le ..) hcap, ?_⟩
      have hinj := (hgood r hr).2
      intro a ha b hb e
      rcases mem_insert.mp ha with ea|ha' <;> rcases mem_insert.mp hb with eb|hb'
      · exact ea.trans eb.symm
      · exact (hf _ hb' ((congrArg f ea.symm).trans e)).elim
      · exact (hf _ ha' ((congrArg f eb.symm).trans e.symm)).elim
      · exact hinj ha' hb' e
    · exact hgood j hj

lemma abs_count {h : ℕ} {a : ι → ℤ}
    (hm : ∀ z, (s.filter fun i => a i = z).card ≤ h) (n : ℕ) :
    (s.filter fun i => (a i).natAbs = n).card ≤ 2*h := by
  classical
  have sub : (s.filter fun i => (a i).natAbs = n) ⊆
      (s.filter fun i => a i = n) ∪ (s.filter fun i => a i = -(n:ℤ)) := by
    intro i hi
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hh : (a i).natAbs = (n:ℤ).natAbs := by simpa using e
    rcases Int.natAbs_eq_natAbs_iff.mp hh with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h'⟩)
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (hm _) (hm _)))

/-- Z is the already centered family. No independence between blocks. -/
theorem signed {h N : ℕ} {a : ι → ℤ}
    (H : Bound M D) (hD : 0 ≤ D) (hd : 0 ≤ δ) (hM : 0 < M)
    (hs : s.card ≤ N) (ha : ∀ i ∈ s, a i ≠ 0)
    (hm : ∀ z, (s.filter fun i => a i = z).card ≤ h)
    (hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) μ)
    (hcov : ∀ i ∈ s, ∀ j ∈ s,
      (∫ w, Z i w * Z j w ∂μ) ≤ δ * kernel (a i).natAbs (a j).natAbs) :
    (∫ w, (∑ i ∈ s, Z i w)^2 ∂μ) ≤ covBudget N M h δ D := by
  obtain ⟨g,hg,hg'⟩ := colours (f := fun i => (a i).natAbs) hM hs (abs_count hm)
  refine (combine (δ := δ) (D := D) hg hint ?_).trans ?_
  rotate_left
  · have hk : ((N / M : ℕ):ℝ) ≤ (N:ℝ) / M := by
      apply (le_div_iff₀ (by positivity : (0:ℝ) < M)).mpr
      exact_mod_cast Nat.div_mul_le_self N M
    unfold covBudget
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul (add_le_add_left hk _) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hD) hd) (by positivity) (by positivity)
  · intro r hr
    obtain ⟨hc,hi⟩ := hg' r hr
    exact block (f := fun i => (a i).natAbs) H hd (fun i hi' => Int.natAbs_pos.mpr (ha i (mem_filter.mp hi').1)) hc hi
      (fun i hi' j hj => hint i (mem_filter.mp hi').1 j (mem_filter.mp hj).1)
      (fun i hi' j hj => hcov i (mem_filter.mp hi').1 j (mem_filter.mp hj).1)

#print axioms signed
end
end GN53.Full.Freq

end AuditFreq

section AuditFreqMoment


namespace GN53.Full.Freq
open MeasureTheory Finset Project
noncomputable section

def term (J : ℝ → Prop) (δ : ℝ) (n : ℤ) (c l : ℝ) : ℝ :=
  ind (J (c + l*n)) - δ

def Pair (ν : Measure ℝ) (J : ℝ → Prop) (δ : ℝ) : Prop :=
  ∀ n m : ℤ, n ≠ 0 → m ≠ 0 → ∀ c d : ℝ,
    Integrable (fun l => term J δ n c l * term J δ m d l) ν ∧
    (∫ l, term J δ n c l * term J δ m d l ∂ν) ≤ δ * kernel n.natAbs m.natAbs

theorem moment {ν : Measure ℝ} {J : ℝ → Prop} {δ D : ℝ} {M : ℕ}
    (H : Bound M D) (hD : 0 ≤ D) (hd : 0 ≤ δ) (hM : 0 < M)
    (hp : Pair ν J δ) (N h : ℕ) :
    Cond.Moment ν J δ (covBudget N M h δ D) N h := by
  intro Y n c hY hm
  let s := Y.filter fun i => n i ≠ 0
  let Z := fun i => term J δ (n i) (c i)
  have ha : ∀ i ∈ s, n i ≠ 0 := fun _ hi => (mem_filter.mp hi).2
  have hint : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun w => Z i w * Z j w) ν :=
    fun i hi j hj => (hp _ _ (ha i hi) (ha j hj) _ _).1
  have hm' : ∀ z, (s.filter fun i => n i = z).card ≤ h :=
    fun z => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hm z)
  exact ⟨sq_int hint, signed H hD hd hM ((card_filter_le _ _).trans hY) ha hm' hint
    (fun i hi j hj => (hp _ _ (ha i hi) (ha j hj) _ _).2)⟩

#print axioms moment
end
end GN53.Full.Freq

end AuditFreqMoment

section AuditCriterion




namespace GN53.Full
noncomputable section
open Finset Project MeasureTheory
set_option maxHeartbeats 2500000
variable {B F t : ℕ} {R P : Finset ℝ} {N : ℝ → Finset ℝ} {w : Marks B R}

/-- The one dimensional arc covariance, without dependence on the pool. -/
def ArcEstimate (B : ℕ) := ∀ F t j : ℕ, j < t →
  Freq.Pair Torus.unit (Cond.arc B t (eps B F) j) (width B t (eps B F) j)

/-- A deterministic certificate on the rounded marks. No selected phase or
selected output points appear in this predicate. -/
structure Plan (N : ℝ → Finset ℝ) (F t : ℕ) (w : Marks B R) where
  L : ℕ
  q : ℝ
  M : ℕ
  D : ℝ
  cut : L ≤ t
  hq : 0 ≤ q
  hm : 0 < M
  hd : 0 ≤ D
  bound : Freq.Bound M D
  geom : Cond.Geometry w t
  mass : ∀ i < t, 0 < (w.pool i).card
  room : ∀ i < t, ∀ x ∈ w.pool i, ∀ j < t, L ≤ j → i < j →
    (Cond.cap t:ℝ) + (Cond.neighbors N x (w.pool j)).card * width B t (eps B F) j +
        τ t * w.mean F t j / 2 ≤ farRate t * w.mean F t j
  tail : ∀ j < t, L ≤ j →
    Freq.covBudget R.card M (Cond.cap t) (width B t (eps B F) j) D ≤
      q * (τ t * w.mean F t j / 2)^2
  small : budget (w.mean F t)
      (fun i => pairs (Torus.err w t (eps B F) i i) (w.pool i) (w.pool i))
      (costs w F t N (Torus.err w t (eps B F))) L t q < 7/8

theorem Plan.build (pl : Plan N F t w) (hb : 1 ≤ B) (ht : 4 ≤ t)
    (hp : P.card ≤ (2*B+1)^F) (arc : ArcEstimate B) :
    Nonempty (Pools B t N R P) := by
  have wd (i : ℕ) : 0 < width B t (eps B F) i := by
    have : (0:ℝ) < B := by exact_mod_cast hb
    have := eps_pos B F
    unfold width
    positivity
  have hit (i : ℕ) (hi : i < t) (x : ℝ) (hx : x ∈ w.pool i) :
      (∫ z, ind (x ∈ w.hits t (eps B F) z i) ∂Torus.square) = width B t (eps B F) i :=
    pl.geom.hit hb hi hx (eps_pos B F) (eps_small B F)
  refine square_pools w hb ht hp pl.cut pl.hq pl.mass hit (Torus.err w t (eps B F))
    ?_ ?_ ?_ pl.small
  · intro i j x y
    unfold Torus.err
    split
    · exact (wd i).le
    · exact le_rfl
  · intro j hj i hi x hx y hy
    have hi' : i < t := by omega
    exact Torus.correlation hx hy (wd i).le (wd j).le (hit i hi' x hx) (hit j hj y hy)
  intro i hi x hx j hj hL hij
  have hin : Cond.Input w N (w.mean F t) t (eps B F) x j Torus.unit
      (Freq.covBudget R.card pl.M (Cond.cap t) (width B t (eps B F) j) pl.D) pl.q :=
    ⟨mul_pos (by exact_mod_cast pl.mass j hj) (wd j), (wd j).le,
     Freq.moment pl.bound pl.hd (wd j).le pl.hm (arc F t j hj) _ _,
     pl.room i hi x hx j hj hL hij,pl.tail j hj hL⟩
  exact Cond.joint_box pl.geom hb ht hi hx (eps_pos B F) (eps_small B F) hin

def Rounding (B : ℕ) := ∀ F : ℕ, ∃ K t₀ : ℕ, 1 ≤ K ∧
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D : ℕ), Instance Q N D →
    ∀ R ⊆ Q, ∀ t ≥ t₀, K*(B+1)^t ≤ R.card → Room t D R.card →
      ∃ w : Marks B R, Nonempty (Plan N F t w)

theorem expansion_of_plan (hb : 1 ≤ B) (arc : ArcEstimate B) (h : Rounding B) :
    Expansion B := by
  apply expand_of_supply hb
  intro F
  obtain ⟨K,t₀,hK,h⟩ := h F
  refine ⟨K,max 4 t₀,hK,?_⟩
  intro Q N D ins R hR P hP t ht hm hr
  obtain ⟨w,⟨pl⟩⟩ := h Q N D ins R hR t (le_of_max_le_right ht) hm hr
  exact pl.build hb (le_of_max_le_left ht) hP arc

theorem reduction_of_plan (hb : 1 ≤ B) (C : ℕ) (arc : ArcEstimate B) (h : Rounding B) :
    Reduction B C := reduce hb C (expansion_of_plan hb arc h)

#print axioms Plan.build
#print axioms expansion_of_plan
#print axioms reduction_of_plan
end
end GN53.Full

end AuditCriterion

section AuditGrid

namespace GN53.Full.Torus
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000

def mark (q : ℕ) (r : ℝ) (k : ℕ) : ℤ := k - q * ⌊r + (k:ℝ)/q⌋

lemma mark_inj {q : ℕ} (r : ℝ) : Set.InjOn (mark q r) (↑(range q)) := by
  intro k hk l hl he
  simp only [mem_coe,mem_range] at hk hl
  let a := ⌊r + (k:ℝ)/q⌋
  let b := ⌊r + (l:ℝ)/q⌋
  change (k:ℤ)-q*a = l-q*b at he
  rcases lt_trichotomy a b with h|h|h
  · nlinarith [show (a:ℤ)+1 ≤ b by omega]
  · rw [h] at he
    omega
  · nlinarith [show (b:ℤ)+1 ≤ a by omega]

theorem grid {q : ℕ} (hq : 0 < q) (r a b : ℝ) (hab : a ≤ b) :
    (∑ k ∈ range q, ind (a < Int.fract (r+(k:ℝ)/q) ∧ Int.fract (r+(k:ℝ)/q) ≤ b)) ≤
      (q:ℝ)*(b-a)+1 := by
  let S := (range q).filter fun k : ℕ => a < Int.fract (r+(k:ℝ)/q) ∧ Int.fract (r+(k:ℝ)/q) ≤ b
  let u := q*(a-r)
  let v := q*(b-r)
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have sub : S.image (mark q r) ⊆ Ioc ⌊u⌋ ⌊v⌋ := by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨_,hl,hr⟩ := mem_filter.mp hk
    have e : (mark q r k:ℝ) = q*(Int.fract (r+(k:ℝ)/q)-r) := by
      unfold mark Int.fract
      push_cast
      field_simp
      ring
    rw [mem_Ioc,Int.floor_lt,Int.le_floor,e]
    exact ⟨mul_lt_mul_of_pos_left (sub_lt_sub_right hl _) hp,
      mul_le_mul_of_nonneg_left (sub_le_sub_right hr _) hp.le⟩
  have hc := card_le_card sub
  rw [card_image_of_injOn (show Set.InjOn (mark q r) ↑S from
    (mark_inj r).mono (show (↑S : Set ℕ) ⊆ ↑(range q) from fun _ h => (mem_filter.mp h).1))] at hc
  have huv : ⌊u⌋ ≤ ⌊v⌋ := Int.floor_mono (mul_le_mul_of_nonneg_left (sub_le_sub_right hab r) hp.le)
  have hcc : (S.card:ℤ) ≤ ⌊v⌋-⌊u⌋ := by
    rw [← Int.card_Ioc_of_le _ _ huv]
    exact_mod_cast hc
  have hcr : (S.card:ℝ) ≤ (⌊v⌋:ℝ)-⌊u⌋ := by exact_mod_cast hcc
  have eq : (∑ k ∈ range q, ind (a < Int.fract (r+(k:ℝ)/q) ∧ Int.fract (r+(k:ℝ)/q) ≤ b)) =
      (S.card:ℝ) := by
    have hs : (S.card:ℝ) = ∑ _k ∈ S, (1:ℝ) := by simp
    rw [hs]
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro k hk
    unfold ind
    split_ifs <;> rfl
  rw [eq]
  have uv : v-u=q*(b-a) := by unfold v u; ring
  linarith only [hcr,uv,Int.floor_le v,Int.lt_floor_add_one u]

#print axioms grid
end
end GN53.Full.Torus

end AuditGrid

section AuditBez

namespace GN53.Full.Torus
set_option maxHeartbeats 1800000
theorem orbit {n m : ℤ} (hn : n ≠ 0) (h : m.natAbs ≤ n.natAbs) :
    ∃ q : ℕ, 0 < q ∧ Freq.kernel n.natAbs m.natAbs = 1 / (q:ℝ) ∧
    ∀ k : ℕ, ∃ u : ℝ, ∃ i j : ℤ, u*n = i ∧ u*m = (k:ℝ)/q + j := by
  let g := Int.gcd n m
  have dn : g ∣ n.natAbs := Nat.gcd_dvd_left _ _
  obtain ⟨q,hq⟩ := dn
  have hq0 : 0 < q := by
    by_contra! hc
    have : q = 0 := by omega
    simp [this,hn] at hq
  have nh : (n.natAbs:ℝ) ≠ 0 := by simp [hn]
  have gg : (n.natAbs:ℝ) = (g:ℝ)*q := by exact_mod_cast hq
  have z : (g:ℝ) / n.natAbs = 1 / (q:ℝ) := by
    have hq' : (q:ℝ) ≠ 0 := by positivity
    exact (div_eq_div_iff nh hq').mpr (by rw [one_mul,gg])
  refine ⟨q,hq0,?_,?_⟩
  · unfold Freq.kernel
    rw [max_eq_left (by exact_mod_cast h : (m.natAbs:ℝ) ≤ n.natAbs)]
    exact z
  intro k
  have sn : (n.sign:ℝ)*(n.natAbs:ℝ) = n := by
    have hh := congrArg (fun z : ℤ => (z:ℝ)) (Int.sign_mul_natAbs n)
    simpa only [Int.cast_mul,Int.cast_natCast] using hh
  have be : (g:ℝ) = n*(Int.gcdA n m:ℝ)+m*(Int.gcdB n m:ℝ) := by
    exact_mod_cast Int.gcd_eq_gcd_ab n m
  refine ⟨(k:ℝ)*Int.gcdB n m/n.natAbs, (k:ℤ)*Int.gcdB n m*n.sign,
    -((k:ℤ)*Int.gcdA n m*n.sign),?_,?_⟩
  · push_cast
    field_simp
    linear_combination - (k:ℝ) * (Int.gcdB n m:ℝ) * sn
  · push_cast
    rw [show (k:ℝ)/q = k*((g:ℝ)/n.natAbs) by rw [z];ring]
    field_simp
    linear_combination -(k:ℝ)*be + (k:ℝ)*(Int.gcdA n m:ℝ)*sn

#print axioms orbit
end GN53.Full.Torus

end AuditBez

section AuditCycle



namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset
set_option maxHeartbeats 2000000
variable {f : ℝ → ℝ}

def wave (f : ℝ → ℝ) (n : ℤ) (c l : ℝ) := f (c+l*n)

lemma Test.wave_ok (h : Test f) (n : ℤ) (c : ℝ) : Test (wave f n c) := by
  refine ⟨h.meas.comp (show Measurable (fun l : ℝ => c+l*n) by fun_prop),fun _ => h.bound _,?_⟩
  intro x k
  unfold wave
  rw [show c+(x+k)*n=c+x*n+((k*n:ℤ):ℝ) by push_cast; ring,h.period]

lemma Test.int (h : Test f) : Integrable f unit := integr h.meas h.bound

lemma Test.per (h : Test f) : Function.Periodic f 1 := fun x => by simpa using h.period x 1

lemma Test.prod {g : ℝ → ℝ} (h : Test f) (k : Test g) : Test (fun z => f z * g z) := by
  refine ⟨h.meas.mul k.meas,fun z => ?_,fun x n => ?_⟩
  · rw [abs_mul]
    simpa using mul_le_mul (h.bound z) (k.bound z) (abs_nonneg _) zero_le_one
  · rw [h.period,k.period]

theorem average (h : Test f) {n : ℤ} (hn : n ≠ 0) (c : ℝ) :
    (∫ z, wave f n c z ∂unit) = ∫ z, f z ∂unit := by
  let g := fun x => f (x+c)
  have hg : Test g := by
    refine ⟨h.meas.comp (show Measurable (fun x : ℝ => x+c) by fun_prop),
      fun _ => h.bound _,?_⟩
    intro x k
    unfold g
    rw [add_right_comm,h.period]
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := by
    rw [intervalIntegrable_iff]
    let _ : IsFiniteMeasure (volume.restrict (Set.uIoc x y)) :=
      ⟨by simp [Set.uIoc,Real.volume_Ioc]⟩
    exact integr hg.meas hg.bound
  have aux := hg.per.intervalIntegral_add_zsmul_eq n 0 hi
  simp only [zsmul_eq_mul,mul_one,zero_add] at aux
  have nr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have eq : (∫ z, wave f n c z ∂unit) = ∫ z, g z ∂unit := by
    have step (z : ℝ) : wave f n c z = g (z*n) := by unfold wave g; rw [add_comm]
    simp only [step,unit,← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [intervalIntegral.integral_comp_mul_right g nr,zero_mul,one_mul,aux,smul_eq_mul,
      inv_mul_cancel_left₀ nr]
  exact eq.trans (translate f h.per c)

#print axioms average
end
end GN53.Full.Torus

end AuditCycle

section AuditRotate

namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset
set_option maxHeartbeats 2500000
variable {f : ℝ → ℝ} {δ : ℝ} {n m : ℤ}

theorem orbit_product (h : Test f) (hnn : ∀ z, 0 ≤ f z)
    (hmass : (∫ l, f l ∂unit) = δ)
    (hgrid : ∀ q : ℕ, 0 < q → ∀ r : ℝ, (∑ k ∈ range q, f (r+(k:ℝ)/q)) ≤ q*δ+1)
    (hn : n ≠ 0) (hle : m.natAbs ≤ n.natAbs) (c d : ℝ) :
    (∫ l, wave f n c l * wave f m d l ∂unit) ≤ δ*δ + δ * Freq.kernel n.natAbs m.natAbs := by
  obtain ⟨q,hq,hker,hshift⟩ := orbit hn hle
  let Y (k : ℕ) (l : ℝ) := wave f n c l * f (d+l*m+(k:ℝ)/q)
  have eq (k : ℕ) :
      (∫ l, Y k l ∂unit) = ∫ l, wave f n c l * wave f m d l ∂unit := by
    obtain ⟨u,i,j,hi,hj⟩ := hshift k
    have step (l : ℝ) : Y k l = wave f n c (l+u) * wave f m d (l+u) := by
      unfold Y wave
      rw [add_mul,add_mul,hi,hj,← add_assoc,← add_assoc,← add_assoc,h.period,h.period]
    simp only [step]
    exact translate _ ((h.wave_ok n c).prod (h.wave_ok m d)).per u
  have yi (k : ℕ) : Integrable (Y k) unit := by
    have e : Y k = fun l => wave f n c l * wave f m (d+(k:ℝ)/q) l := by
      funext l
      unfold Y wave
      rw [add_right_comm d]
    rw [e]
    exact ((h.wave_ok n c).prod (h.wave_ok _ _)).int
  have bound (l : ℝ) :
      (∑ k ∈ range q, Y k l) ≤ wave f n c l * (q*δ+1) := by
    unfold Y
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hgrid q hq _) (hnn _)
  have hb := integral_mono (integrable_finsetSum _ (fun k _ => yi k))
    ((h.wave_ok n c).int.mul_const (q*δ+1)) bound
  rw [integral_finsetSum _ (fun k _ => yi k),integral_mul_const,average h hn c,hmass] at hb
  simp only [eq,sum_const,card_range,nsmul_eq_mul] at hb
  rw [hker]
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ hp).mp
  refine hb.trans_eq ?_
  field_simp
#print axioms orbit_product
end
end GN53.Full.Torus

end AuditRotate

section AuditArc



namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset
set_option maxHeartbeats 2400000

theorem pair {J : ℝ → Prop} {δ : ℝ} (h : Test (fun r => ind (J r)))
    (hm : (∫ r, ind (J r) ∂unit) = δ)
    (hg : ∀ q : ℕ, 0 < q → ∀ r : ℝ, (∑ k ∈ range q, ind (J (r+(k:ℝ)/q))) ≤ q*δ+1) :
    Freq.Pair unit J δ := by
  intro n m hn hn' c d
  let f (r : ℝ) := ind (J r)
  let A := wave f n c
  let T := wave f m d
  have ha : Test A := h.wave_ok n c
  have ht : Test T := h.wave_ok m d
  have a : (∫ r, A r ∂unit) = δ := (average h hn c).trans hm
  have b : (∫ r, T r ∂unit) = δ := (average h hn' d).trans hm
  have ub : (∫ r, A r*T r ∂unit) ≤ δ*δ + δ * Freq.kernel n.natAbs m.natAbs := by
    rcases le_total m.natAbs n.natAbs with l|l
    · exact orbit_product h (fun _ => ind_nn _) hm hg hn l c d
    have he : Freq.kernel n.natAbs m.natAbs = Freq.kernel m.natAbs n.natAbs := by
      unfold Freq.kernel
      rw [Nat.gcd_comm,max_comm]
    rw [he]
    simp_rw [mul_comm (A _) (T _)]
    exact orbit_product h (fun _ => ind_nn _) hm hg hn' l d c
  have e : (fun r => Freq.term J δ n c r * Freq.term J δ m d r) =
      (fun r => A r*T r - A r*δ - δ*T r + δ*δ) := by
    funext r
    unfold A T wave f Freq.term
    ring
  have h1 := (ha.prod ht).int
  have h2 := ha.int.mul_const δ
  have h3 := ht.int.const_mul δ
  have h4 := integrable_const (μ:=unit) (δ*δ)
  rw [e]
  refine ⟨((h1.sub h2).sub h3).add h4,?_⟩
  have h12 : Integrable (fun r => A r*T r - A r*δ) unit := h1.sub h2
  have h123 : Integrable (fun r => A r*T r - A r*δ - δ*T r) unit := h12.sub h3
  rw [integral_add h123 h4,integral_sub h12 h3,
    integral_sub h1 h2, integral_mul_const, integral_const_mul,a,b,integral_const]
  simp only [probReal_univ,one_smul]
  linarith

theorem arcs {B : ℕ} (hb : 1 ≤ B) : ArcEstimate B := by
  intro F t i hi
  let η := eps B F
  let a := B * (∑ k ∈ range i, target B t η k)
  let b := target B t η i
  have hp := eps_pos B F
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hB0 : (0:ℝ) < B := by linarith
  have hd (k : ℕ) : 0 ≤ width B t η k := by unfold width η; positivity
  have hn (k : ℕ) : 0 ≤ acc B t η k := by
    induction k with
    | zero => simp [acc]
    | succ k ih => rw [acc]; exact add_nonneg (by positivity) (hd k)
  have ht (k : ℕ) : 0 ≤ target B t η k := add_nonneg (mul_nonneg hB0.le (hn k)) (hd k)
  have ha : 0 ≤ a := mul_nonneg hB0.le (sum_nonneg fun k _ => ht k)
  have he : b-a = width B t η i := by unfold a b; rw [target_step];ring
  have hl : a ≤ b := sub_nonneg.mp (he.symm ▸ hd i)
  have hu : b < 1 := by
    have hs := single_le_sum (f := target B t η) (fun k _ => ht k) (mem_range.mpr hi)
    have hs' : B * (∑ k ∈ range t, target B t η k) < η := target_total hb t hp
    have he' : η ≤ 1 := eps_small _ _
    unfold b
    nlinarith [ht i]
  apply pair (valid B t η i)
  · have hc := Cond.arc_mass ha hl hu 0
    simp only [add_zero,he] at hc
    exact hc
  intro q hq r
  exact (grid hq r a b hl).trans_eq (by rw [he])

theorem via_rounding {B : ℕ} (hb : 1 ≤ B) (C : ℕ) (h : Rounding B) :
    Reduction B C := reduction_of_plan hb C (arcs hb) h

#print axioms arcs
#print axioms via_rounding
end
end GN53.Full.Torus

end AuditArc

section AuditParallel

namespace GN53.Full.Parallel
noncomputable section
open Finset MeasureTheory Project
open scoped Classical

def num (a c : ℤ) := a.toNat / Nat.gcd a.toNat c.toNat

lemma reduce_ratio {a c : ℤ} (ha : 0 < a) (hc : 0 < c) :
    0 < num a c ∧ num a c ≤ a.toNat ∧
    Nat.Coprime (num a c) (num c a) ∧
    (num a c : ℤ)*c = (num c a : ℤ)*a := by
  have h : 0 < a.toNat := by omega
  have d := Nat.gcd_pos_of_pos_left c.toNat h
  have e : num a c * Nat.gcd a.toNat c.toNat = a.toNat :=
    Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have f : num c a * Nat.gcd a.toNat c.toNat = c.toNat := by
    unfold num
    rw [Nat.gcd_comm c.toNat]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  refine ⟨Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at e; omega),
    Nat.div_le_self _ _,?_,?_⟩
  · unfold num
    rw [Nat.gcd_comm c.toNat]
    exact Nat.coprime_div_gcd_div_gcd d
  have eq : num a c * c.toNat = num c a * a.toNat := by
    calc
      _ = num a c * (num c a * Nat.gcd a.toNat c.toNat) := congrArg _ f.symm
      _ = num c a * (num a c * Nat.gcd a.toNat c.toNat) := by ring
      _ = _ := congrArg _ e
  have e' := congrArg (fun n : ℕ => (n : ℤ)) eq
  simpa only [Nat.cast_mul, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hc.le] using e'

lemma divides {a b c d : ℤ} (ha : 0 < a) (hc : 0 < c) (h : a*d-b*c = 0) :
    (num a c : ℤ) ∣ a ∧ (num a c : ℤ) ∣ b := by
  obtain ⟨_,_,co,e⟩ := reduce_ratio ha hc
  have e' : (num a c : ℤ)*d = (num c a : ℤ)*b := by
    apply mul_left_cancel₀ ha.ne'
    linear_combination (num a c : ℤ)*h + b*e
  have k : IsCoprime (num a c : ℤ) (num c a : ℤ) := by
    exact_mod_cast co
  exact ⟨k.dvd_of_dvd_mul_left ⟨c,e.symm⟩, k.dvd_of_dvd_mul_left ⟨d,e'.symm⟩⟩

#print axioms divides
end
end GN53.Full.Parallel

end AuditParallel

section AuditWeighted


namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset Parallel
set_option maxHeartbeats 2500000
lemma ratio_orbit {n m : ℤ} (hn : 0 < n) (hm : 0 < m) (k : ℕ) :
    ∃ u : ℝ, ∃ i j : ℤ, u*n = i ∧ u*m = (k:ℝ)/num n m + j := by
  obtain ⟨hq,_,hc,he⟩ := reduce_ratio hn hm
  let a := num n m
  let b := num m n
  have eg : (1:ℝ) = a * (Nat.gcdA a b:ℝ) + b * (Nat.gcdB a b:ℝ) := by
    have hh := Nat.gcd_eq_gcd_ab a b
    rw [show a.gcd b = 1 from hc] at hh
    exact_mod_cast hh
  have e : (a:ℝ)*m=b*n := by exact_mod_cast he
  have na : (a:ℝ) ≠ 0 := by unfold a; positivity
  have nn : (n:ℝ) ≠ 0 := by positivity
  refine ⟨(k:ℝ)*Nat.gcdB a b/n, (k:ℤ)*Nat.gcdB a b,-((k:ℤ)*Nat.gcdA a b),?_,?_⟩
  · push_cast
    field_simp
  · change _ = (k:ℝ)/a + _
    push_cast
    field_simp
    linear_combination (k:ℝ)*(Nat.gcdB a b:ℝ)*e - (k:ℝ)*n*eg

variable {f g : ℝ → ℝ} {δ ε : ℝ} {n m : ℤ}

theorem unequal (h : Test f) (h' : Test g) (hnn : ∀ z, 0 ≤ f z)
    (hmass : (∫ l, f l ∂unit) = δ)
    (hgrid : ∀ q : ℕ, 0 < q → ∀ r : ℝ, (∑ k ∈ range q, g (r+(k:ℝ)/q)) ≤ q*ε+1)
    (hn : 0 < n) (hm : 0 < m) (c d : ℝ) :
    (∫ l, wave f n c l * wave g m d l ∂unit) ≤ δ*ε + δ / num n m := by
  let q := num n m
  have hq : 0 < q := (reduce_ratio hn hm).1
  have hshift := ratio_orbit hn hm
  let Y (k : ℕ) (l : ℝ) := wave f n c l * g (d+l*m+(k:ℝ)/q)
  have eq (k : ℕ) :
      (∫ l, Y k l ∂unit) = ∫ l, wave f n c l * wave g m d l ∂unit := by
    obtain ⟨u,i,j,hi,hj⟩ := hshift k
    have step (l : ℝ) : Y k l = wave f n c (l+u) * wave g m d (l+u) := by
      unfold Y wave
      rw [add_mul,add_mul,hi,hj,← add_assoc,← add_assoc,← add_assoc,h.period,h'.period]
    simp only [step]
    exact translate _ ((h.wave_ok n c).prod (h'.wave_ok m d)).per u
  have yi (k : ℕ) : Integrable (Y k) unit := by
    have e : Y k = fun l => wave f n c l * wave g m (d+(k:ℝ)/q) l := by
      funext l
      unfold Y wave
      rw [add_right_comm d]
    rw [e]
    exact ((h.wave_ok n c).prod (h'.wave_ok _ _)).int
  have bound (l : ℝ) :
      (∑ k ∈ range q, Y k l) ≤ wave f n c l * (q*ε+1) := by
    unfold Y
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hgrid q hq _) (hnn _)
  have hb := integral_mono (integrable_finsetSum _ (fun k _ => yi k))
    ((h.wave_ok n c).int.mul_const (q*ε+1)) bound
  rw [integral_finsetSum _ (fun k _ => yi k),integral_mul_const,average h hn.ne' c,hmass] at hb
  simp only [eq,sum_const,card_range,nsmul_eq_mul] at hb
  change _ ≤ δ*ε + δ/(q:ℝ)
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  apply (mul_le_mul_iff_right₀ hp).mp
  refine hb.trans_eq ?_
  field_simp
#print axioms unequal
end
end GN53.Full.Torus

end AuditWeighted

section AuditDirected

namespace GN53.Full.Torus
noncomputable section
open MeasureTheory Project Finset Parallel
set_option maxHeartbeats 2200000
variable {B t F i j : ℕ} {R : Finset ℝ} {w : Marks B R} {x y : ℝ}

def directed (w : Marks B R) (t : ℕ) (η : ℝ) (i _j : ℕ) (x y : ℝ) :=
  if Cond.freq w.a w.b x y = 0 then width B t η i / (num (w.a x) (w.a y):ℝ) else 0

lemma first_pos (g : Cond.Geometry w t) (hB : 1 ≤ B) (hx : x ∈ w.pool i) :
    0 < w.a x := by
  obtain ⟨X,hX,h⟩ := g.band
  have hb : (1:ℝ) ≤ B := by exact_mod_cast hB
  have h1 := (h x (w.inside i hx)).1
  have h2 := g.slope
  have h3 : 1 ≤ w.u * x := by nlinarith
  have h4 : radius B i ≤ 1/2 := by
    unfold radius
    have hl' : (4:ℝ) ≤ 4*B*((i:ℝ)+1) := by nlinarith
    have hh : (4:ℝ) ≤ 4*B*((i:ℝ)+1)*((i:ℝ)+2) := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h5 := (abs_le.mp (w.ha i x hx)).1
  exact_mod_cast (show (0:ℝ) < w.a x by linarith)

theorem directed_corr (g : Cond.Geometry w t) (hb : 1 ≤ B) (hi : i < t) (hj : j < t)
    (hx : x ∈ w.pool i) (hy : y ∈ w.pool j) (F : ℕ) :
    (∫ z, ind (x ∈ w.hits t (eps B F) z i) * ind (y ∈ w.hits t (eps B F) z j) ∂square) ≤
      width B t (eps B F) i * width B t (eps B F) j + directed w t (eps B F) i j x y := by
  let η := eps B F
  have hp := eps_pos B F
  have wd (k : ℕ) : 0 ≤ width B t η k := by unfold width η; positivity
  have hx' : (∫ z, ind (x ∈ w.hits t η z i) ∂square) = width B t η i :=
    g.hit hb hi hx hp (eps_small B F)
  have hy' : (∫ z, ind (y ∈ w.hits t η z j) ∂square) = width B t η j :=
    g.hit hb hj hy hp (eps_small B F)
  unfold directed
  split
  next he =>
    have nx := first_pos g hb hx
    have ny := first_pos g hb hy
    have hn : (w.a x,w.b x) ≠ (0,0) := by simp [nx.ne']
    simp only [emit hx t η] at hx'
    rw [uniform (valid _ _ _ _) hn] at hx'
    have hg (q : ℕ) (hq : 0 < q) (r : ℝ) :
        (∑ k ∈ range q, pulse B t η j (r+(k:ℝ)/q)) ≤ q*width B t η j+1 := by
      let a := B * (∑ k ∈ range j, target B t η k)
      have e : target B t η j - a = width B t η j := by
        unfold a
        rw [target_step]
        ring
      have h := grid hq r a (target B t η j) (sub_nonneg.mp (e.symm ▸ wd j))
      rw [e] at h
      exact h
    obtain ⟨m,h⟩ := hit_int w t η i x
    obtain ⟨n,k⟩ := hit_int w t η j y
    have hI : Integrable (fun z => ind (x ∈ w.hits t η z i) * ind (y ∈ w.hits t η z j)) square :=
      integr (m.mul n) (fun z => by
        rw [abs_mul]
        simpa using mul_le_mul (h z) (k z) (abs_nonneg _) zero_le_one)
    unfold square at hI ⊢
    rw [integral_prod_symm _ hI]
    apply le_trans (integral_mono hI.integral_prod_right (integrable_const (μ:=unit)
      (width B t η i * width B t η j + width B t η i / (num (w.a x) (w.a y):ℝ))) ?_)
    · simp [η]
    intro v
    have hh := unequal (valid B t η i) (valid B t η j) (fun _ => ind_nn _) hx' hg nx ny
      (v*w.b x) (v*w.b y)
    simpa only [emit hx t η, emit hy t η, lin, wave, add_comm (v * (w.b x:ℝ)),
      add_comm (v * (w.b y:ℝ))] using hh
  next he =>
    have h := correlation hx hy (wd i) (wd j) hx' hy'
    unfold Cond.freq at he
    rw [err,ite_eq_right he] at h
    exact h
#print axioms directed_corr
end
end GN53.Full.Torus

end AuditDirected

section AuditSieve


namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000

structure Slopes where
  u : ℝ
  v : ℝ
  hu : 1/8 ≤ u ∧ u ≤ 1/4
  hv : 1/8 ≤ v ∧ v ≤ 1/4

def a (s : Slopes) (x : ℝ) := rounded (s.u*x)
def b (s : Slopes) (x : ℝ) := rounded (s.v*x)
def density (B i : ℕ) := 4 * (radius B i)^2
def raw (B : ℕ) (s : Slopes) (U : Finset ℝ) (i : ℕ) :=
  U.filter fun x => |(a s x:ℝ)-s.u*x| ≤ radius B i ∧ |(b s x:ℝ)-s.v*x| ≤ radius B i

def regular (B t : ℕ) (e : ℝ) (s : Slopes) (U : Finset ℝ) :=
  ∀ i < t, |((raw B s U i).card:ℝ) - density B i * U.card| ≤ e

def bad (B t : ℕ) (e : ℝ) (s : Slopes) (R : Finset ℝ) (N : ℝ → Finset ℝ) :=
  R.filter fun x => ¬ regular B t e s (Cond.neighbors N x R)
def large (t : ℕ) (s : Slopes) (R : Finset ℝ) :=
  R.filter fun x => t^12 < Int.gcd (a s x) (b s x)

variable {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L i : ℕ} {s : Slopes} {e h : ℝ}

def marks (B t : ℕ) (e : ℝ) (s : Slopes) (R : Finset ℝ) (N : ℝ → Finset ℝ) :
    Marks B R where
  u := s.u
  v := s.v
  a := a s
  b := b s
  pool i := raw B s R i \ (bad B t e s R N ∪ large t s R)
  hu := abs_le.mpr ⟨by linarith [s.hu.1],s.hu.2⟩
  hv := abs_le.mpr ⟨by linarith [s.hv.1],s.hv.2⟩
  inside _ _ hx := (mem_filter.mp (mem_sdiff.mp hx).1).1
  ha _ _ hx := (mem_filter.mp (mem_sdiff.mp hx).1).2.1
  hb _ _ hx := (mem_filter.mp (mem_sdiff.mp hx).1).2.2

theorem retained {x : ℝ} (hx : x ∈ (marks B t e s R N).pool i) :
    regular B t e s (Cond.neighbors N x R) ∧ Int.gcd (a s x) (b s x) ≤ t^12 := by
  have xr := (marks B t e s R N).inside i hx
  have hh := (mem_sdiff.mp hx).2
  simp [bad,large,xr] at hh
  exact hh

theorem band (ins : Instance Q N D) (sub : R ⊆ Q) (hm : 10 ≤ R.card) :
    ∃ X : ℝ, 8 ≤ X ∧ ∀ y ∈ R, X ≤ y ∧ y ≤ 2*X := by
  obtain ⟨X,_,hh⟩ := ins.band
  refine ⟨X,?_,fun y hy => hh y (sub hy)⟩
  by_contra! hn
  have hc : R.card ≤ (range 9).card := by
    apply card_le_card_of_injOn (fun x => ⌊x-X⌋₊)
    · intro x hx
      apply mem_range.mpr
      have := hh x (sub hx)
      exact Nat.floor_lt (by linarith) |>.mpr (by norm_num; linarith)
    intro x hx y hy eq
    have h₁ := hh x (sub hx)
    have h₂ := hh y (sub hy)
    have h₃ := Nat.floor_le (show 0 ≤ x-X by linarith)
    have h₄ := Nat.lt_floor_add_one (x-X)
    change ⌊x-X⌋₊ = ⌊y-X⌋₊ at eq
    rw [eq] at h₃ h₄
    by_contra hne
    exact (ins.dist x (sub hx) y (sub hy) hne).not_gt
      (abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one (y-X)],
        by linarith [Nat.floor_le (show 0 ≤ y-X by linarith)]⟩)
  rw [card_range] at hc
  omega

theorem geom (ins : Instance Q N D) (sub : R ⊆ Q) (hm : 10 ≤ R.card) :
    Cond.Geometry (marks B t e s R N) t :=
  ⟨fun x hx y hy => ins.dist x (sub hx) y (sub hy),s.hu.1,band ins sub hm,
    fun _ _ _ hx => (retained hx).2⟩

structure Success (B t : ℕ) (e h : ℝ) (s : Slopes) (R : Finset ℝ)
    (N : ℝ → Finset ℝ) : Prop where
  main : regular B t e s R
  sources : ((bad B t e s R N).card:ℝ) ≤ h
  gcd : ((large t s R).card:ℝ) ≤ h

theorem lower (ok : Success B t e h s R N) (hi : i < t) :
    density B i * R.card - e - 2*h ≤ ((marks B t e s R N).pool i).card := by
  have cc : (raw B s R i).card ≤ ((marks B t e s R N).pool i).card +
      ((bad B t e s R N).card + (large t s R).card) := by
    have u := card_union_le (bad B t e s R N) (large t s R)
    have v := card_sdiff_add_card_inter (raw B s R i) (bad B t e s R N ∪ large t s R)
    have z := card_le_card (inter_subset_right (s₁ := raw B s R i)
      (s₂ := bad B t e s R N ∪ large t s R))
    change (raw B s R i).card ≤ (raw B s R i \ _).card + _
    omega
  have cc' := Nat.cast_le (α := ℝ) |>.mpr cc
  push_cast at cc'
  linarith [(abs_le.mp (ok.main i hi)).1,ok.sources,ok.gcd]

theorem upper (ins : Instance Q N D) (sub : R ⊆ Q) {x : ℝ}
    (hx : x ∈ (marks B t e s R N).pool i) {j : ℕ} (hj : j < t) :
    ((Cond.neighbors N x ((marks B t e s R N).pool j)).card:ℝ) ≤ density B j * D + e := by
  have xr := (marks B t e s R N).inside i hx
  have c : Cond.neighbors N x R ⊆ (N x).erase x := by
    intro y hy
    obtain ⟨hy,hn,ha⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨Ne.symm hn,ha.elim id (ins.sym x (sub xr) y (sub hy))⟩
  have d := card_le_card c
  rw [card_erase_of_mem (ins.self x (sub xr))] at d
  have dd : (Cond.neighbors N x R).card ≤ D := by have := ins.cap x (sub xr); omega
  have inc : Cond.neighbors N x ((marks B t e s R N).pool j) ⊆
      raw B s (Cond.neighbors N x R) j := by
    intro y hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    obtain ⟨yr,hr⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨yr,ha⟩,hr⟩
  have hd := mul_le_mul_of_nonneg_left (show ((Cond.neighbors N x R).card:ℝ) ≤ D by
    exact_mod_cast dd) (show 0 ≤ density B j by unfold density; positivity)
  have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_card inc)
  linarith [(abs_le.mp ((retained hx).1 j hj)).2]

#print axioms geom
#print axioms lower
#print axioms upper
end
end GN53.Full.Sieve

end AuditSieve

section AuditSieveRoom

namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000
variable {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L i : ℕ} {s : Slopes} {e h : ℝ}

def base (t : ℕ) := (1:ℝ)/((t:ℝ)-1+1/(t:ℝ)^2)

theorem base_bound (ht : 4 ≤ t) (room : Room t D R.card) :
    0 ≤ base t ∧ base t ≤ 1 ∧ (D:ℝ) ≤ base t * R.card := by
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast ht
  have hp : (0:ℝ) < t := by linarith
  have hd : 1 ≤ (t:ℝ)-1+1/(t:ℝ)^2 := by
    linarith [show (0:ℝ) < 1/(t:ℝ)^2 by positivity]
  have hdp : 0 < (t:ℝ)-1+1/(t:ℝ)^2 := by linarith
  unfold base
  refine ⟨by positivity,(div_le_iff₀ hdp).mpr (by linarith),?_⟩
  unfold Room at room
  have hr := Nat.cast_le (α := ℝ) |>.mpr room
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ t)] at hr
  push_cast at hr
  rw [div_mul_eq_mul_div,le_div_iff₀ hdp]
  field_simp
  linarith only [hr]

def predicted (B : ℕ) (R : Finset ℝ) (i : ℕ) := density B i * R.card

structure Numeric (B F t L : ℕ) (R : Finset ℝ) (e h : ℝ) : Prop where
  err : ∀ j < t, 2*e + 2*h ≤ τ t * predicted B R j / 8
  zero : ∀ j < t, L ≤ j → (Cond.cap t:ℝ) ≤
    τ t * predicted B R j / 8 * width B t (eps B F) j

theorem half (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ht : 4 ≤ t) (hi : i < t) :
    predicted B R i / 2 ≤ ((marks B t e s R N).pool i).card := by
  have ee := abs_nonneg _ |>.trans (ok.main i hi)
  have hp : 0 ≤ predicted B R i := by unfold predicted density; positivity
  have hτ := mul_le_mul_of_nonneg_right (slack ht).2.1 hp
  have hl := lower ok hi
  change predicted B R i - e - 2*h ≤ _ at hl
  linarith [num.err i hi]

theorem mass (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ht : 4 ≤ t) (hb : 1 ≤ B) (hm : 10 ≤ R.card) (hi : i < t) :
    0 < ((marks B t e s R N).pool i).card := by
  have hp : 0 < predicted B R i / 2 := by
    have : 0 < R.card := by omega
    unfold predicted density radius
    positivity
  exact_mod_cast hp.trans_le (half ok num ht hi)

theorem load (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ins : Instance Q N D) (sub : R ⊆ Q) (ht : 4 ≤ t) (hr : Room t D R.card)
    {x : ℝ} (hx : x ∈ (marks B t e s R N).pool i) {j : ℕ} (hj : j < t) :
    ((Cond.neighbors N x ((marks B t e s R N).pool j)).card:ℝ) ≤
    base t * ((marks B t e s R N).pool j).card + τ t * predicted B R j / 8 := by
  obtain ⟨bp,bu,bd⟩ := base_bound ht hr
  have ee := abs_nonneg _ |>.trans (ok.main j hj)
  have hh := (Nat.cast_nonneg _).trans ok.gcd
  have l := lower ok hj
  change predicted B R j - e - 2*h ≤ _ at l
  have p : density B j * D ≤ base t * predicted B R j := by
    unfold predicted
    nlinarith only [mul_le_mul_of_nonneg_left bd
      (show 0 ≤ density B j by unfold density; positivity)]
  linarith only [upper ins sub hx hj,p,mul_le_mul_of_nonneg_left l bp,
    mul_le_mul_of_nonneg_right bu (show 0 ≤ e+2*h by linarith),num.err j hj]

theorem room (ok : Success B t e h s R N) (num : Numeric B F t L R e h)
    (ins : Instance Q N D) (sub : R ⊆ Q) (ht : 4 ≤ t) (hr : Room t D R.card)
    (hb : 1 ≤ B) {x : ℝ} (hx : x ∈ (marks B t e s R N).pool i)
    {j : ℕ} (hj : j < t) (hL : L ≤ j) :
    (Cond.cap t:ℝ) + (Cond.neighbors N x ((marks B t e s R N).pool j)).card *
        width B t (eps B F) j + τ t * (marks B t e s R N).mean F t j / 2 ≤
      farRate t * (marks B t e s R N).mean F t j := by
  have wd : 0 < width B t (eps B F) j := by
    have := eps_pos B F
    unfold width
    positivity
  have h₁ := mul_le_mul_of_nonneg_right (load ok num ins sub ht hr hx hj) wd.le
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (half ok num ht hj) (slack ht).1.le) wd.le
  unfold Marks.mean
  change _ ≤ (base t + τ t) * _
  linarith only [num.zero j hj hL,h₁,h₂]

#print axioms base_bound
#print axioms mass
#print axioms load
#print axioms room
end
end GN53.Full.Sieve

end AuditSieveRoom

section AuditLedger


namespace GN53.Full.Ledger
noncomputable section
open Finset Project Sieve
open scoped Classical
set_option maxHeartbeats 2200000
variable {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D F L i j : ℕ}
  {s : Slopes} {e h : ℝ}

def floorMass (B F t : ℕ) (R : Finset ℝ) (i : ℕ) :=
  predicted B R i / 2 * width B t (eps B F) i

lemma width_pos (hb : 1 ≤ B) (F t i : ℕ) : 0 < width B t (eps B F) i := by
  have := eps_pos B F
  unfold width
  positivity

lemma pos (hb : 1 ≤ B) (F t i : ℕ) (hm : 10 ≤ R.card) : 0 < floorMass B F t R i := by
  apply mul_pos _ (width_pos hb F t i)
  have : 0 < R.card := by omega
  unfold predicted Sieve.density radius
  positivity

lemma floor_le (hb : 1 ≤ B) (ht : 4 ≤ t) (ok : Success B t e h s R N)
    (nu : Numeric B F t L R e h) (hi : i < t) :
    floorMass B F t R i ≤ (marks B t e s R N).mean F t i :=
  mul_le_mul_of_nonneg_right (Sieve.half ok nu ht hi) (width_pos hb F t i).le

lemma edges_bound (ins : Instance Q N D) (sub : R ⊆ Q) (ht : 4 ≤ t) (hr : Room t D R.card)
    (ok : Success B t e h s R N) (nu : Numeric B F t L R e h) (i : ℕ) (hj : j < t) :
    let w := marks B t e s R N
    Pick.count (Adj N) (w.pool i) (w.pool j) ≤
      (w.pool i).card * (farRate t * (w.pool j).card) := by
  intro w
  unfold Pick.count
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro x hx
  have eq : (∑ y ∈ w.pool j, Pick.edge (Adj N) x y) =
      ((Cond.neighbors N x (w.pool j)).card:ℝ) := by
    unfold Cond.neighbors
    rw [show ∀ T : Finset ℝ, (T.card:ℝ) = ∑ _y ∈ T, (1:ℝ) from fun T => by simp,sum_filter]
    apply sum_congr rfl
    intro y _
    unfold Pick.edge
    split_ifs <;> rfl
  rw [eq]
  have hh : predicted B R j / 2 ≤ ((w.pool j).card:ℝ) := Sieve.half ok nu ht hj
  have hl : ((Cond.neighbors N x (w.pool j)).card:ℝ) ≤
      base t * (w.pool j).card + τ t * predicted B R j / 8 := Sieve.load ok nu ins sub ht hr hx hj
  change _ ≤ (base t + τ t)*_
  linarith only [hl,mul_le_mul_of_nonneg_left hh (slack ht).1.le,
    mul_nonneg (slack ht).1.le (Nat.cast_nonneg (α:=ℝ) (w.pool j).card)]

def limit (μ E : ℕ → ℝ) (L t : ℕ) (q : ℝ) : ℝ :=
  (∑ i ∈ range t, (E i / (scale L t i * μ i)^2 + (t:ℝ)*q/τ t)) +
  ∑ j ∈ range L, ∑ i ∈ range j, 16 * (farRate t + E i / (μ i * μ j))

lemma budget_le {w : Marks B R} {μ E : ℕ → ℝ} {q : ℝ}
    (cut : L ≤ t) (ht : 4 ≤ t)
    (hp : ∀ i < t, 0 < μ i)
    (hw : ∀ i < t, μ i ≤ w.mean F t i)
    (hd : ∀ i, 0 ≤ width B t (eps B F) i)
    (hE : ∀ i, 0 ≤ E i)
    (k : ℕ → ℕ → ℝ → ℝ → ℝ)
    (cost : ∀ i j, pairs (k i j) (w.pool i) (w.pool j) ≤ E i)
    (edge : ∀ i, ∀ j < t, Pick.count (Adj N) (w.pool i) (w.pool j) ≤
         (w.pool i).card * (farRate t * (w.pool j).card)) :
    budget (w.mean F t) (fun i => pairs (k i i) (w.pool i) (w.pool i))
      (costs w F t N k) L t q ≤ limit μ E L t q := by
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have h := mem_range.mp hi
    apply add_le_add_left
    have hs : 0 < scale L t i := by unfold scale; split; norm_num; exact (slack ht).1
    have hl := mul_pos hs (hp i h)
    have hle := mul_le_mul_of_nonneg_left (hw i h) hs.le
    exact (div_le_div_of_nonneg_right (cost i i) (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (hE i) (pow_pos hl 2) (pow_le_pow_left₀ hl.le hle 2))
  apply sum_le_sum
  intro j hj
  apply sum_le_sum
  intro i hi
  have hj' := (mem_range.mp hj).trans_le cut
  have hi' := (mem_range.mp hi).trans hj'
  have pl := mul_pos (hp i hi') (hp j hj')
  have hl := mul_le_mul (hw i hi') (hw j hj') (hp j hj').le ((hp i hi').trans_le (hw i hi')).le
  have pp := pl.trans_le hl
  have hm : costs w F t N k i j ≤
      farRate t * (w.mean F t i * w.mean F t j) + E i := by
    unfold costs Marks.mean
    refine (add_le_add (mul_le_mul_of_nonneg_left (edge i j hj') (mul_nonneg (hd i) (hd j)))
      (cost i j)).trans_eq ?_
    ring
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (div_le_div_of_nonneg_right hm pp.le).trans ?_
  rw [add_div,mul_div_cancel_right₀ _ pp.ne']
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (hE _) pl hl)

#print axioms budget_le
#print axioms edges_bound
end
end GN53.Full.Ledger

end AuditLedger

section AuditSieveNumeric

namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 2400000
variable {B t j L F : ℕ} {R : Finset ℝ} {A q e : ℝ}

lemma density_bounds (hb : 1 ≤ B) (hj : j < t) :
    1/(16 * (B:ℝ)^2 * (t:ℝ)^4) ≤ density B j ∧ density B j ≤ 1 := by
  have hB : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hj' : (j:ℝ)+1 ≤ t := by exact_mod_cast hj
  have ht : (1:ℝ) ≤ t := by linarith
  have hd : 4 ≤ 4*(B:ℝ)*(j+1:ℝ)*(j+2:ℝ) := by
    calc
      _ ≤ 4*(B:ℝ)*1*1 := by linarith
      _ ≤ _ := by gcongr <;> linarith
  have hu : 4*(B:ℝ)*(j+1:ℝ)*(j+2:ℝ) ≤ 8*B*(t:ℝ)^2 := by
    calc
      _ ≤ 4*(B:ℝ)*t*(2*t) := by gcongr; linarith
      _ = _ := by ring
  have hr : 1/(8*B*(t:ℝ)^2) ≤ radius B j :=
    one_div_le_one_div_of_le (by linarith) hu
  have hl : radius B j ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) hd
  unfold density
  constructor
  · calc
      _ = 4*(1/(8*B*(t:ℝ)^2))^2 := by field_simp; ring
      _ ≤ _ := by gcongr
  · have hn : 0 ≤ radius B j := by unfold radius; positivity
    nlinarith

theorem err_bound (hb : 1 ≤ B) (ht : 64*B ≤ t) (hj : j < t)
    (he : e ≤ R.card/(t:ℝ)^10) :
    2*e + 2*(R.card/(t:ℝ)^10) ≤ τ t * predicted B R j / 8 := by
  have ht' : (64:ℝ)*B ≤ t := by exact_mod_cast ht
  have hp : 0 < t := by omega
  have hh := (density_bounds hb hj).1
  unfold predicted τ
  calc
    _ ≤ 4*(R.card/(t:ℝ)^10) := by linarith
    _ ≤ 1/(4*(t:ℝ)^4) * (1/(16*(B:ℝ)^2*(t:ℝ)^4) * R.card) / 8 := by
      have hsq : 2048*(B:ℝ)^2 ≤ (t:ℝ)^2 := by
        nlinarith [pow_le_pow_left₀ (by positivity) ht' 2]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg (α := ℝ) R.card)]
    _ ≤ _ := by gcongr

lemma zero_of_tail {m M H w X u : ℝ} (hm : 0 < m) (hw : 0 < w)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (ha : 1 ≤ A) (hq : q ≤ 1)
    (hx : 0 ≤ X) (hu : 0 ≤ u) (hu' : u ≤ 1) (hxm : X ≤ m)
    (tail : Freq.covBudget m M H w A ≤ q * (u * (X / 2 * w) / 2)^2) :
    H ≤ u * X / 8 * w := by
  have lo : 2*H*w*m ≤ Freq.covBudget m M H w A := by
    unfold Freq.covBudget
    calc
      _ ≤ (m/M + 2*H)*w*m := by gcongr; exact le_add_of_nonneg_left (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) ha
  have hux : u*X ≤ m := (mul_le_of_le_one_left hx hu').trans hxm
  have hq' := mul_le_mul_of_nonneg_right hq (sq_nonneg (u * (X / 2 * w) / 2))
  apply le_of_mul_le_mul_right _ (show 0 < w*m by positivity)
  nlinarith only [lo,tail,hq',
    mul_le_mul_of_nonneg_right hux (show 0 ≤ u*X*w^2 by positivity),
    show 0 ≤ u*X*w^2*m by positivity]

theorem numeric_of_tail (hb : 1 ≤ B) (ht : 64*B ≤ t) (hm : 0 < R.card)
    (he : e ≤ R.card/(t:ℝ)^10) (ha : 1 ≤ A) (hq : q ≤ 1)
    (tail : ∀ j < t, L ≤ j →
      Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A ≤
        q * (τ t * floorMass B F t R j / 2)^2) :
    Numeric B F t L R e (R.card/(t:ℝ)^10) := by
  refine ⟨fun _ hj => err_bound hb ht hj he,?_⟩
  intro i hi hl
  have hs := slack (show 4 ≤ t by omega)
  exact zero_of_tail (by exact_mod_cast hm) (width_pos hb F t i)
    (by positivity) (by positivity) ha hq (by unfold predicted density; positivity)
    hs.1.le (by linarith [hs.2.1]) (mul_le_of_le_one_left (by positivity)
      (density_bounds hb hi).2) (tail i hi hl)

lemma prob_budget (ht : 16 ≤ t) (hm : 0 < R.card) {c : ℝ}
    (hc : c ≤ 1/(t:ℝ)^12) :
    c + R.card*c/(R.card/(t:ℝ)^10) +
      R.card*(64/((t^12:ℕ):ℝ))/(R.card/(t:ℝ)^10) < 3/4 := by
  have hp : (16:ℝ) ≤ t := by exact_mod_cast ht
  have tp : 0 < (t:ℝ) := by linarith
  have mp : (0:ℝ) < R.card := by exact_mod_cast hm
  push_cast
  have h2 : (t:ℝ)^2 ≤ (t:ℝ)^12 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    _ ≤ 1/(t:ℝ)^2 + R.card*(1/(t:ℝ)^12)/(R.card/(t:ℝ)^10) +
        R.card*(64/(t:ℝ)^12)/(R.card/(t:ℝ)^10) := by
      have h := hc.trans (one_div_le_one_div_of_le (by positivity) h2)
      gcongr
    _ = 66/(t:ℝ)^2 := by field_simp; ring
    _ < _ := by field_simp; nlinarith

lemma err_choice (ht : 1 ≤ t) (R : Finset ℝ) :
    R.card/(t:ℝ)^15 ≤ R.card/(t:ℝ)^10 := by
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast ht) (by decide))

#print axioms prob_budget
#print axioms err_choice
#print axioms density_bounds
#print axioms err_bound
#print axioms numeric_of_tail
end
end GN53.Full.Sieve

end AuditSieveNumeric

section AuditSieveTail

namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 3000000
variable {B t j L F : ℕ} {R : Finset ℝ} {A : ℝ}

def penalty (t : ℕ) : ℝ := 1/(t:ℝ)^8
def radix (B : ℕ) := Real.sqrt (B+1)
def price (B F : ℕ) := 33292288*(B:ℝ)^5 / eps B F

lemma cap_bound (ht : 1 ≤ t) : (Cond.cap t:ℝ) ≤ 63*(t:ℝ)^12 := by
  unfold Cond.cap
  push_cast
  linarith [one_le_pow₀ (show (1:ℝ) ≤ t by exact_mod_cast ht) (n := 12)]

lemma tail_calc {m M w H a b u d v : ℝ} (hm : M ≤ m) (hp : 0 < M)
    (hw : 0 < w) (hb : 0 < b) (hu : 1 ≤ u) (ha : 0 ≤ a)
    (hh : H ≤ 63*u^12) (hd : 1/(16*b^2*u^4) ≤ d)
    (hv : 33292288*b^5*u^36*a ≤ v) (eq : w = v/(4*b*M)) :
    Freq.covBudget m M H w a ≤ 1/u^8 * (1/(4*u^4) * (d*m/2*w) / 2)^2 := by
  have up : 0 < u := by linarith
  have mp := hp.trans_le hm
  have hd' : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hx : m/M + 2*H ≤ 127*u^12*(m/M) := by
    have h1 := one_le_pow₀ hu (n := 12)
    have h2 := (one_le_div hp).mpr hm
    nlinarith only [hh,h1,h2,mul_le_mul_of_nonneg_left h2 (show 0 ≤ u^12 by positivity),
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ m/M by positivity)]
  have hv' : 33292288*b^5*u^36*a ≤ w*(4*b*M) := hv.trans_eq ((eq_div_iff (by positivity)).mp eq).symm
  unfold Freq.covBudget
  calc
    _ ≤ 127*u^12*(m/M)*w*m*a := by gcongr
    _ ≤ 1/u^8 * (1/(4*u^4) * (1/(16*b^2*u^4)*m/2*w) / 2)^2 := by
      field_simp
      apply le_of_mul_le_mul_left _ hb
      linarith only [hv']
    _ ≤ _ := by gcongr

lemma radix_gt (hb : 1 ≤ B) : 1 < radix B := by
  unfold radix
  have h : (1:ℝ) ≤ B := by exact_mod_cast hb
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ B+1 by positivity),Real.sqrt_nonneg (B+1:ℝ)]

theorem tail (hb : 1 ≤ B) (ht : 1 ≤ t) (hm : (B+1)^t ≤ R.card)
    (ha : 0 ≤ A) (hl : price B F * (t:ℝ)^36 * A ≤ radix B ^ L)
    (hj : j < t) (hL : L ≤ j) :
    Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A ≤
      penalty t * (τ t * floorMass B F t R j / 2)^2 := by
  have hh := hl.trans (pow_le_pow_right₀ (radix_gt hb).le hL)
  have hv : 33292288*(B:ℝ)^5*(t:ℝ)^36*A ≤ eps B F * radix B ^ j := by
    unfold price at hh
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (eps_pos B F)] at hh
    exact hh.trans_eq (mul_comm _ _)
  apply tail_calc (by exact_mod_cast hm) (by positivity) (width_pos hb F t j)
    (by positivity) (by exact_mod_cast ht) ha (cap_bound ht) (density_bounds hb hj).1 hv
  simp only [width,radix,Nat.cast_pow,Nat.cast_add,Nat.cast_one]

#print axioms tail_calc
#print axioms tail
end
end GN53.Full.Sieve

end AuditSieveTail

section AuditSieveCut

namespace GN53.Full.Sieve
noncomputable section
open Filter Real
set_option maxHeartbeats 2200000
variable {B t : ℕ}

def splitAt (t : ℕ) := ⌊√(t:ℝ)/16⌋₊
def coeff (B : ℕ) := log (radix B)/64

theorem split_size (t : ℕ) : splitAt t ≤ t ∧ 256*(splitAt t:ℝ)^2 ≤ (t:ℝ) := by
  have h : (splitAt t:ℝ) ≤ √(t:ℝ)/16 := Nat.floor_le (by positivity)
  have d : 256*(splitAt t:ℝ)^2 ≤ (t:ℝ) := by
    nlinarith only [sq_sqrt (Nat.cast_nonneg (α := ℝ) t),
      pow_le_pow_left₀ (by positivity) h 2]
  refine ⟨?_,d⟩
  have d' : 256*(splitAt t)^2 ≤ t := by exact_mod_cast d
  nlinarith

lemma coeff_pos (hb : 1 ≤ B) : 0 < coeff B := div_pos (log_pos (radix_gt hb)) (by norm_num)

theorem exp_room (hb : 1 ≤ B) (F : ℕ) :
    ∀ᶠ t : ℕ in atTop, price B F * (t:ℝ)^36 * exp (coeff B * √(t:ℝ)) ≤
      radix B ^ splitAt t := by
  have hc := coeff_pos hb
  have hlog := log_pos (radix_gt hb)
  have hp : 0 < price B F := by unfold price; have := eps_pos B F; positivity
  have hs : Tendsto (fun t : ℕ => √(t:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlo := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < coeff B/36 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlo,
    hs.eventually (eventually_ge_atTop ((log (price B F) + log (radix B))/coeff B)),
    eventually_ge_atTop 1] with t hl ht ht'
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast ht'
  have ht0 : (0:ℝ) < t := by linarith
  rw [Real.norm_of_nonneg (log_nonneg ht1),Real.norm_of_nonneg (by positivity),
    ← Real.sqrt_eq_rpow] at hl
  have hr : 0 < radix B := zero_lt_one.trans (radix_gt hb)
  have hs' : √(t:ℝ)/16 < (splitAt t:ℝ)+1 := Nat.lt_floor_add_one _
  have hu := mul_lt_mul_of_pos_right hs' hlog
  have hv := (div_le_iff₀ hc).mp ht
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_mul (by positivity)
    (by positivity),log_mul hp.ne' (by positivity),log_pow,log_pow,log_exp]
  unfold coeff at *
  linarith only [hl,hu,hv,mul_nonneg (Real.sqrt_nonneg (t:ℝ)) hlog.le]

#print axioms split_size
#print axioms exp_room
end
end GN53.Full.Sieve

end AuditSieveCut

section AuditSieveLow

namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 2800000
variable {B F t i j K : ℕ} {R : Finset ℝ}

def E (B F t : ℕ) (R : Finset ℝ) (i : ℕ) :=
  width B t (eps B F) i * (32256 * R.card)

def weight (B : ℕ) (i : ℕ) := ((i:ℝ)+1)^9 / radix B ^ i
def factor (B F : ℕ) := 132120576*(B:ℝ)^5 / eps B F

lemma sum_weight (hb : 1 ≤ B) : Summable (weight B) := by
  have hs := radix_gt hb
  have hp : 0 < radix B := by linarith
  have h : ‖(radix B)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hs
  have hu := summable_pow_mul_geometric_of_norm_lt_one 9 h
  have hv := (summable_nat_add_iff 1).mpr hu
  refine (hv.mul_right (radix B)).congr ?_
  intro n
  simp only [weight,Nat.cast_add,Nat.cast_one,pow_succ,inv_pow]
  field_simp

lemma weighted_term (hb : 1 ≤ B) (hk : 1 ≤ K) (hm : K*(B+1)^t ≤ R.card) (i : ℕ) :
    ((i:ℝ)+1) * (E B F t R i / (floorMass B F t R i)^2) ≤
      factor B F / K * weight B i := by
  have hp := eps_pos B F
  have hw := width_pos hb F t i
  have hK : (0:ℝ) < K := by exact_mod_cast hk
  have hr : 0 < radix B := zero_lt_one.trans (radix_gt hb)
  have hR : (K:ℝ)*((B:ℝ)+1)^t ≤ R.card := by exact_mod_cast hm
  have hm' : (0:ℝ) < R.card := lt_of_lt_of_le (by positivity) hR
  have h₁ := (density_bounds hb (Nat.lt_succ_self i)).1
  rw [Nat.cast_succ] at h₁
  have h₂ : 0 < density B i := by unfold density radius; positivity
  unfold E floorMass predicted
  calc
    _ ≤ ((i:ℝ)+1) * ((width B t (eps B F) i * (32256 * R.card)) /
      (1/(16*(B:ℝ)^2*((i:ℝ)+1)^4) * R.card / 2 * width B t (eps B F) i)^2) := by
        gcongr
    _ = factor B F * weight B i * (((B:ℝ)+1)^t / R.card) := by
      unfold factor weight
      rw [show width B t (eps B F) i = eps B F * radix B ^ i /
        (4*B*((B:ℝ)+1)^t) from rfl]
      field_simp
      ring
    _ ≤ factor B F * weight B i * (1 / K) := by
      have h : 0 ≤ factor B F * weight B i := by unfold factor weight; positivity
      exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hm' hK).mpr (by linarith)) h
    _ = _ := by ring

theorem weighted_sum (hb : 1 ≤ B) (F : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ t : ℕ, ∀ R : Finset ℝ, K*(B+1)^t ≤ R.card →
      (∑ i ∈ range t, ((i:ℝ)+1) * (E B F t R i / (floorMass B F t R i)^2)) ≤ 1/64 := by
  obtain ⟨K,hk⟩ := exists_nat_gt (max (0:ℝ) (64 * factor B F * ∑' i, weight B i))
  have hK := lt_of_le_of_lt (le_max_left _ _) hk
  have hK' : 1 ≤ K := by exact_mod_cast hK
  refine ⟨K,hK',?_⟩
  intro t R hm
  refine (sum_le_sum (fun i _ => weighted_term hb hK' hm i)).trans ?_
  rw [← mul_sum]
  have hp := eps_pos B F
  have hr : 0 < radix B := zero_lt_one.trans (radix_gt hb)
  have h := (sum_weight hb).sum_le_tsum (range t) (fun i _ => by unfold weight; positivity)
  refine (mul_le_mul_of_nonneg_left h (by unfold factor; positivity : 0 ≤ factor B F / K)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hK]
  linarith only [lt_of_le_of_lt (le_max_right _ _) hk]

#print axioms weighted_sum
end
end GN53.Full.Sieve

end AuditSieveLow

section AuditSieveBudget

namespace GN53.Full.Sieve
noncomputable section
open Finset Ledger
set_option maxHeartbeats 3000000
variable {B F t i j L : ℕ} {R : Finset ℝ} {A : ℝ}

lemma ratio (hb : 1 ≤ B) (hm : 10 ≤ R.card) (hi : i < j) :
    E B F t R i / (floorMass B F t R i * floorMass B F t R j) ≤
      E B F t R j / (floorMass B F t R j)^2 := by
  have hp := pos hb F t i hm
  have hp' := pos hb F t j hm
  have wi := width_pos hb F t i
  have wj := width_pos hb F t j
  have hd : density B j ≤ density B i := by
    unfold density radius
    gcongr
  rw [div_le_div_iff₀ (by positivity) (by positivity),sq]
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp'.le
  unfold E floorMass predicted
  linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ width B t (eps B F) i *
    width B t (eps B F) j * (R.card:ℝ)^2 by positivity)]

lemma high {w m M H u : ℝ}
    (hw : 0 ≤ w) (hm : M ≤ m) (hp : 0 < M) (hh : 0 ≤ H) (ha : 1 ≤ A)
    (ht : Freq.covBudget m M H w A ≤ penalty t * (u/2)^2) (hu : 0 < u) :
    w * (32256*m) / u^2 ≤ 8064*penalty t := by
  have mp := hp.trans_le hm
  have h : w*m ≤ Freq.covBudget m M H w A := by
    unfold Freq.covBudget
    have hg : 1 ≤ m/M + 2*H := by linarith [(one_le_div hp).mpr hm]
    exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hw hg) mp.le)
      (le_mul_of_one_le_right (by positivity) ha)
  rw [div_le_iff₀ (by positivity)]
  linarith only [h.trans ht]

theorem cost (hb : 1 ≤ B) (ht : 64 ≤ t) (hm : (B+1)^t ≤ R.card) (hm' : 10 ≤ R.card)
    (ha : 1 ≤ A) (hL : L ≤ t) (ls : 256*(L:ℝ)^2 ≤ t)
    (tail : ∀ j < t, L ≤ j →
      Freq.covBudget R.card ((B+1)^t:ℕ) (Cond.cap t) (width B t (eps B F) j) A ≤
        penalty t * (τ t * floorMass B F t R j / 2)^2)
    (hs : (∑ i ∈ range t, ((i:ℝ)+1) * (E B F t R i / (floorMass B F t R i)^2)) ≤ 1/64) :
    limit (floorMass B F t R) (E B F t R) L t (penalty t) < 7/8 := by
  let μ := floorMass B F t R
  let v := E B F t R
  let f := fun i : ℕ => ((i:ℝ)+1) * (v i / (μ i)^2)
  have hv (i : ℕ) : 0 ≤ v i := mul_nonneg (width_pos hb F t i).le (by positivity)
  have hf (i : ℕ) : 0 ≤ f i := by
    have := hv i
    unfold f
    positivity
  have hq : 0 ≤ penalty t := by unfold penalty; positivity
  have hsl := slack (show 4 ≤ t by omega)
  have hp (i : ℕ) : 0 < μ i := pos hb F t i hm'
  have h₁ (i : ℕ) (hi : i ∈ range t) :
      v i / (scale L t i * μ i)^2 + (t:ℝ)*penalty t/τ t ≤
        4*f i + (8064*penalty t + (t:ℝ)*penalty t/τ t) := by
    unfold scale
    split
    · have he : v i / ((1/2:ℝ)*μ i)^2 = 4 * (v i/(μ i)^2) := by
        rw [mul_pow,div_mul_eq_div_div]; ring
      rw [he]
      have hx : 0 ≤ v i/(μ i)^2 := div_nonneg (hv i) (sq_nonneg _)
      unfold f
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hx]
    next hn =>
      have hh : v i / (τ t * μ i)^2 ≤ 8064*penalty t :=
        high (width_pos hb F t i).le (by exact_mod_cast hm) (by positivity)
          (by positivity) ha (tail i (mem_range.mp hi) (le_of_not_gt hn))
          (mul_pos hsl.1 (hp i))
      linarith [hf i]
  have h₂ (j : ℕ) (_hj : j ∈ range L) :
      (∑ i ∈ range j, 16*(farRate t + v i/(μ i*μ j))) ≤
        16*f j + 16*(L:ℝ)*farRate t := by
    refine (sum_le_sum (g := fun _ => 16*(farRate t + v j/(μ j)^2))
      (fun i hi => mul_le_mul_of_nonneg_left (add_le_add_right
        (ratio hb hm' (mem_range.mp hi)) _) (by norm_num))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    have h : (j:ℝ) ≤ L := by exact_mod_cast (mem_range.mp _hj).le
    unfold f
    linarith [mul_le_mul_of_nonneg_right h hsl.2.2.1.le,div_nonneg (hv j) (sq_nonneg (μ j))]
  refine lt_of_le_of_lt (add_le_add (sum_le_sum h₁) (sum_le_sum h₂)) ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h₃ : ∑ i ∈ range t, f i ≤ 1/64 := hs
  have h₄ := (sum_le_sum_of_subset_of_nonneg (range_mono hL) (fun i _ _ => hf i)).trans h₃
  have ht' : (64:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0:ℝ) < t := by linarith
  have h₅ : (L:ℝ)*(16*L*farRate t) ≤ 1/8 := by
    have hh : (t:ℝ) * farRate t ≤ 2 := by
      nlinarith only [hsl.2.2.2,hsl.1,mul_le_mul_of_nonneg_right
        (show (2:ℝ) ≤ t by linarith) hsl.2.2.1.le]
    linarith only [hh,mul_le_mul_of_nonneg_right ls hsl.2.2.1.le]
  have h₆ : (t:ℝ)*(8064*penalty t + (t:ℝ)*penalty t/τ t) ≤ 1/4 := by
    unfold penalty τ
    field_simp
    have h7 : (64:ℝ)^2 ≤ (t:ℝ)^2 := pow_le_pow_left₀ (by norm_num) ht' 2
    have h8 : (64:ℝ)^5 ≤ (t:ℝ)^5 := pow_le_pow_left₀ (by norm_num) ht' 5
    nlinarith only [h7,h8,mul_le_mul_of_nonneg_right h7 (show (0:ℝ) ≤ (t:ℝ)^5 by positivity)]
  linarith only [h₃,h₄,h₅,h₆]

#print axioms ratio
#print axioms cost
end
end GN53.Full.Sieve

end AuditSieveBudget

section AuditNumeric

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

end AuditNumeric

section AuditFreqGram

namespace GN53.Full.Freq
open Finset
noncomputable section

def coord (a d : ℕ) : ℝ :=
  if d ∣ a then Real.sqrt (Nat.totient d) / Real.sqrt a else 0

def energy (s t : Finset ℕ) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ t, (a.gcd b : ℝ) / Real.sqrt ((a:ℝ)*b)

lemma gram {a b : ℕ} {T : Finset ℕ} (ha : 0 < a) (ht : a.divisors ⊆ T) :
    (a.gcd b : ℝ) / Real.sqrt ((a:ℝ)*b) = ∑ d ∈ T, coord a d * coord b d := by
  have hp := Nat.gcd_pos_of_pos_left b ha
  have sub : (a.gcd b).divisors ⊆ T := fun d hd =>
    ht (Nat.mem_divisors.mpr ⟨dvd_trans (Nat.dvd_of_mem_divisors hd) (Nat.gcd_dvd_left a b),ha.ne'⟩)
  have e : (a.gcd b : ℝ) = ∑ d ∈ (a.gcd b).divisors, (Nat.totient d : ℝ) := by
    exact_mod_cast (Nat.sum_totient (a.gcd b)).symm
  rw [e, sum_div,Real.sqrt_mul (by positivity)]
  refine Eq.trans (sum_congr rfl ?_) (sum_subset sub ?_)
  · intro d hd
    have h := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
    simp only [coord,ite_eq_left h.1,ite_eq_left h.2, div_mul_div_comm,Real.mul_self_sqrt
      (Nat.cast_nonneg (Nat.totient d))]
  · intro d _ hd
    unfold coord
    split_ifs with h k
    · exact (hd (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h k,hp.ne'⟩)).elim
    all_goals simp

lemma energy_eq {s : Finset ℕ} (t T : Finset ℕ)
    (hp : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ s, a.divisors ⊆ T) :
    energy s t = ∑ d ∈ T, (∑ a ∈ s, coord a d) * (∑ b ∈ t, coord b d) := by
  unfold energy
  simp only [sum_mul]
  rw [sum_comm (s := T)]
  refine sum_congr rfl fun a ha => ?_
  simp only [mul_sum]
  rw [sum_comm (s := T)]
  exact sum_congr rfl fun b _ => gram (hp a ha) (ht a ha)

theorem cross {s t : Finset ℕ} (hs : ∀ a ∈ s, 0 < a) (ht : ∀ a ∈ t, 0 < a) :
    (energy s t)^2 ≤ energy s s * energy t t := by
  let T := (s ∪ t).biUnion Nat.divisors
  have h1 : ∀ a ∈ s, a.divisors ⊆ T :=
    fun a ha _ hd => mem_biUnion.mpr ⟨a,mem_union_left _ ha,hd⟩
  have h2 : ∀ a ∈ t, a.divisors ⊆ T :=
    fun a ha _ hd => mem_biUnion.mpr ⟨a,mem_union_right _ ha,hd⟩
  rw [energy_eq t T hs h1,energy_eq s T hs h1,energy_eq t T ht h2]
  simp only [← sq]
  exact sum_mul_sq_le_sq_mul_sq T (fun d => ∑ a ∈ s, coord a d) (fun d => ∑ a ∈ t, coord a d)

/-- Induction step after one prime has been stripped. The fibres need not
be disjoint after stripping. C is the common bound before normalization. -/
theorem layer_step {ι : Type*} {I : Finset ι} {S : ι → Finset ℕ}
    {K : ι → ι → ℝ} {x : ι → ℝ} {C L : ℝ}
    (hp : ∀ i ∈ I, ∀ a ∈ S i, 0 < a)
    (hk : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ K i j)
    (hc : 0 ≤ C) (hx : ∀ i ∈ I, 0 ≤ x i)
    (hf : ∀ i ∈ I, energy (S i) (S i) ≤ C * (x i)^2)
    (hl : ∑ i ∈ I, ∑ j ∈ I, K i j * (x i * x j) ≤ L) :
    ∑ i ∈ I, ∑ j ∈ I, K i j * energy (S i) (S j) ≤ C * L := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hc)
  simp only [mul_sum]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (hk i hi j hj)
  have xi := hx i hi
  have xj := hx j hj
  have hnn : 0 ≤ energy (S j) (S j) := by
    unfold energy
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  apply le_of_sq_le_sq _ (by positivity)
  refine (cross (hp i hi) (hp j hj)).trans ?_
  refine (mul_le_mul (hf i hi) (hf j hj) hnn (by positivity)).trans ?_
  exact le_of_eq (by ring)

#print axioms layer_step
#print axioms cross
end
end GN53.Full.Freq

end AuditFreqGram

section AuditFreqSplit

namespace GN53.Full.Freq
noncomputable section
open Finset

def primeK (p i j : ℕ) : ℝ := (1 / Real.sqrt p) ^ (Nat.dist i j)
def val (p a : ℕ) := a.factorization p
def strip (p a : ℕ) := ordCompl[p] a
def piece (p : ℕ) (s : Finset ℕ) (i : ℕ) :=
  (s.filter fun a => val p a = i).image (strip p)

variable {a b p i j : ℕ}
lemma gcd_strip (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    strip p (a.gcd b) = (strip p a).gcd (strip p b) := by
  unfold strip
  apply Nat.eq_of_factorization_eq
    (Nat.ordCompl_pos p (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne').ne'
    (Nat.gcd_pos_of_pos_left _ (Nat.ordCompl_pos p ha)).ne'
  intro l
  rw [Nat.factorization_ordCompl, Nat.factorization_gcd ha hb,
    Nat.factorization_gcd (Nat.ordCompl_pos p ha).ne' (Nat.ordCompl_pos p hb).ne',
    Nat.factorization_ordCompl,Nat.factorization_ordCompl]
  by_cases e : l = p
  · subst l; simp
  · simp [Finsupp.erase_ne e]

lemma factor_real (p a : ℕ) :
    (a:ℝ) = (Real.sqrt p) ^ (val p a + val p a) * (strip p a : ℝ) := by
  rw [← two_mul, pow_mul, Real.sq_sqrt (by positivity)]
  exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self a p).symm

lemma sqrt_factor (p a : ℕ) :
    Real.sqrt a = (Real.sqrt p) ^ (val p a) * Real.sqrt (strip p a) := by
  conv_lhs => rw [factor_real p a,← two_mul,pow_mul',Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity)]

lemma split_ratio (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime) :
    (a.gcd b:ℝ) / Real.sqrt ((a:ℝ)*b) =
      primeK p (val p a) (val p b) *
      (((strip p a).gcd (strip p b):ℝ) / Real.sqrt ((strip p a:ℝ)*strip p b)) := by
  have he : val p (a.gcd b) = min (val p a) (val p b) := by
    simp [val,Nat.factorization_gcd ha hb]
  have hm : val p a + val p b =
      Nat.dist (val p a) (val p b) +
      (val p (a.gcd b) + val p (a.gcd b)) := by rw [he]; unfold Nat.dist; omega
  have hn : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    sqrt_factor p a, sqrt_factor p b, factor_real p (a.gcd b), gcd_strip ha hb,
    mul_mul_mul_comm ((Real.sqrt p) ^ val p a), ← pow_add, hm, pow_add _ (Nat.dist _ _) _, primeK,div_pow,one_pow]
  rw [mul_comm ((Real.sqrt p) ^ Nat.dist _ _),mul_assoc, mul_div_mul_left _ _
    (by positivity : (Real.sqrt p) ^ (val p (a.gcd b) + val p (a.gcd b)) ≠ 0)]
  ring

lemma inj_strip (s : Finset ℕ) (p i : ℕ) :
    Set.InjOn (strip p) ↑(s.filter fun a => val p a = i) := by
  intro a ha b hb he
  have e : a.factorization p = b.factorization p :=
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  exact (Nat.ordProj_mul_ordCompl_eq_self a p).symm.trans
    ((congrArg₂ (· * ·) (congrArg (p ^ ·) e) he).trans (Nat.ordProj_mul_ordCompl_eq_self b p))
lemma piece_count (p : ℕ) (s : Finset ℕ) (i : ℕ) :
    (piece p s i).card = (s.filter fun a => val p a = i).card :=
  card_image_of_injOn (inj_strip s p i)

lemma split_energy {s : Finset ℕ} (hs : ∀ a ∈ s, 0 < a) (hp : p.Prime) :
    energy s s = ∑ i ∈ s.image (val p), ∑ j ∈ s.image (val p),
      primeK p i j * energy (piece p s i) (piece p s j) := by
  let I := s.image (val p)
  have hv : ∀ a ∈ s, val p a ∈ I := fun a ha => mem_image_of_mem _ ha
  unfold energy piece
  rw [← sum_fiberwise_of_maps_to hv]
  refine sum_congr rfl fun i _ => ?_
  simp only [sum_image (inj_strip s p _),mul_sum]
  rw [sum_comm (s := s.image (val p))]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_fiberwise_of_maps_to hv]
  refine sum_congr rfl fun j _ => sum_congr rfl fun b hb => ?_
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  rw [split_ratio (hs a ha).ne' (hs b hb).ne' hp,ea,eb]

#print axioms split_energy

end
end GN53.Full.Freq

end AuditFreqSplit

section AuditFreqIter

namespace GN53.Full.Freq
noncomputable section
open Finset

/-- Uniform local estimate. The denominator M controls the smallest nonempty layer. -/
def Factor (M : ℕ) (ε : ℝ) (p : ℕ) (L : ℝ) : Prop :=
  ∀ (I : Finset ℕ) (y : ℕ → ℝ), (∀ i ∈ I, 1/(M:ℝ) ≤ y i) → (∑ i ∈ I, y i) = 1 →
    ∑ i ∈ I, ∑ j ∈ I, primeK p i j *
      (Real.sqrt (y i ^ (1+ε)) * Real.sqrt (y j ^ (1+ε))) ≤ L

theorem iterate {P s : Finset ℕ} {M : ℕ} {ε : ℝ} {L : ℕ → ℝ}
    (he : 0 < ε) (hs : ∀ a ∈ s, 0 < a) (hm : s.card ≤ M)
    (hP : ∀ p ∈ P, Nat.Prime p)
    (hL : ∀ p ∈ P, 0 ≤ L p) (hf : ∀ p ∈ P, Factor M ε p (L p))
    (hc : ∀ a ∈ s, ∀ p, val p a ≠ 0 → p ∈ P) :
    energy s s ≤ (s.card:ℝ) ^ (1+ε) * ∏ p ∈ P, L p := by
  induction P using Finset.induction_on generalizing s with
  | empty =>
    have h1 : ∀ a ∈ s, a = 1 := by
      intro a ha
      apply Nat.eq_of_factorization_eq (hs a ha).ne' one_ne_zero
      intro p
      have h : val p a = 0 := by by_contra hh; exact notMem_empty _ (hc a ha p hh)
      simpa [val] using h
    by_cases h : s.Nonempty
    · obtain ⟨a,ha⟩ := h
      have e : s = {1} := by
        ext b
        rw [mem_singleton]
        exact ⟨h1 b, fun eb => by rw [eb,← h1 a ha]; exact ha⟩
      simp [e,energy]
    · simp [not_nonempty_iff_eq_empty.mp h,energy, Real.zero_rpow (by positivity : 1+ε ≠ 0)]
  | @insert p P hp ih =>
    by_cases h : s.Nonempty
    · have n := card_pos.mpr h
      have n' : 0 < (s.card:ℝ) := by positivity
      have pp := hP p (mem_insert_self ..)
      let I := s.image (val p)
      let S := piece p s
      let y := fun i => ((S i).card:ℝ) / s.card
      have hy (i) (hi : i ∈ I) : 1/(M:ℝ) ≤ y i := by
        obtain ⟨a,ha,e⟩ := mem_image.mp hi
        have hn : 0 < (S i).card := card_pos.mpr
          ⟨strip p a,mem_image_of_mem _ (mem_filter.mpr ⟨ha,e⟩)⟩
        exact div_le_div₀ (by positivity) (by exact_mod_cast hn) n' (by exact_mod_cast hm)
      have hsum : ∑ i ∈ I, y i = 1 := by
        have hv : Set.MapsTo (val p) s I := fun _ ha => mem_image_of_mem _ ha
        simp only [y,S,piece_count,← sum_div,← Nat.cast_sum,← card_eq_sum_card_fiberwise hv]
        exact div_self n'.ne'
      have hpos : ∀ i ∈ I, ∀ a ∈ S i, 0 < a := by
        intro i _ a ha
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        exact Nat.ordCompl_pos p (hs b (mem_filter.mp hb).1).ne'
      have hprod : 0 ≤ ∏ q ∈ P, L q :=
        prod_nonneg fun q hq => hL q (mem_insert_of_mem hq)
      rw [split_energy hs pp,prod_insert hp, mul_comm (L p),← mul_assoc]
      refine layer_step (S := S) hpos (fun i _ j _ => by unfold primeK; positivity)
        (by positivity) (fun i _ => Real.sqrt_nonneg _) ?_ (hf p (mem_insert_self ..) I y hy hsum)
      intro i hi
      have hcard : (S i).card ≤ M := (piece_count p s i).le.trans ((card_filter_le _ _).trans hm)
      have cov : ∀ a ∈ S i, ∀ q, val q a ≠ 0 → q ∈ P := by
        intro a ha q hq
        obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
        simp only [val,strip,Nat.factorization_ordCompl] at hq
        by_cases e : q = p
        · simp [e] at hq
        rw [Finsupp.erase_ne e] at hq
        exact (mem_insert.mp (hc b (mem_filter.mp hb).1 q hq)).resolve_left e
      refine (ih (hpos i hi) hcard (fun q hq => hP q (mem_insert_of_mem hq))
        (fun q hq => hL q (mem_insert_of_mem hq))
        (fun q hq => hf q (mem_insert_of_mem hq)) cov).trans_eq ?_
      have hy' : 0 ≤ y i := by unfold y; positivity
      rw [Real.sq_sqrt (by positivity), mul_right_comm, ← Real.mul_rpow (by positivity) hy',
        show (s.card:ℝ) * y i = (S i).card from mul_div_cancel₀ _ n'.ne']
    · simp [not_nonempty_iff_eq_empty.mp h,energy, Real.zero_rpow (by positivity : 1+ε ≠ 0)]

theorem bound_of_factors {M : ℕ} {ε : ℝ} {L : ℕ → ℝ} {T : Finset ℕ}
    (he : 0 < ε) (ht : ∀ p ∈ T, Nat.Prime p)
    (hL : ∀ p : ℕ, p.Prime → 0 ≤ L p) (hT : ∀ p : ℕ, p.Prime → p ∉ T → L p = 1)
    (hf : ∀ p : ℕ, p.Prime → Factor M ε p (L p)) :
    Bound M ((M:ℝ)^ε * ∏ p ∈ T, L p) := by
  apply Sharp.bound
  intro s hs hm
  let P := T ∪ s.biUnion Nat.primeFactors
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := by
    rcases mem_union.mp h with h|h
    · exact ht p h
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp h
    exact (Nat.mem_primeFactors.mp ha).1
  have hsub : T ⊆ P := subset_union_left
  have eq : ∏ p ∈ T, L p = ∏ p ∈ P, L p :=
    prod_subset hsub (fun p h h' => hT p (hp p h) h')
  have hc (a) (ha : a ∈ s) (p) (h : val p a ≠ 0) : p ∈ P := by
    apply mem_union_right
    exact mem_biUnion.mpr ⟨a,ha,by simpa [← Nat.support_factorization, Finsupp.mem_support_iff,val] using h⟩
  refine (iterate he hs hm hp (fun p h => hL p (hp p h)) (fun p h => hf p (hp p h)) hc).trans ?_
  rw [Real.rpow_add_of_nonneg (by positivity) (by norm_num) he.le,Real.rpow_one,eq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm) he.le) (by positivity))
      (prod_nonneg fun p h => hL p (hp p h))

#print axioms bound_of_factors

def off (p i j : ℕ) : ℝ := if i = j then 0 else primeK p i j
def rate (p : ℕ) : ℝ := 1 / Real.sqrt p

lemma half_row {s : Finset ℕ} {i : ℕ} {t : ℝ}
    (ht : 0 ≤ t) (hu : t ≤ 3/4) (hne : ∀ j ∈ s, i ≠ j)
    (hin : Set.InjOn (fun j => Nat.dist i j - 1) s) :
    ∑ j ∈ s, t ^ Nat.dist i j ≤ 4*t := by
  let f := fun j => Nat.dist i j - 1
  have h := hasSum_geometric_of_lt_one ht (show t < 1 by linarith)
  have h' : ∑ k ∈ s.image f, t^k ≤ (1-t)⁻¹ :=
    h.summable.sum_le_tsum _ (fun _ _ => by positivity) |>.trans_eq h.tsum_eq
  rw [sum_image hin] at h'
  have e : (1-t)⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-t)]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h'.trans e) ht)
  rw [sum_mul]
  exact sum_le_sum fun j hj => by
    have hne' := hne j hj
    rw [← pow_succ,show Nat.dist i j - 1 + 1 = Nat.dist i j by unfold Nat.dist; omega]

lemma rate_bounds {p : ℕ} (hp : p.Prime) : 0 < rate p ∧ rate p ≤ 3/4 := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold rate
  have h' : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr (by linarith)
  refine ⟨by positivity, (div_le_iff₀ h').mpr ?_⟩
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)]

lemma row {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (i : ℕ) :
    ∑ j ∈ s, off p i j ≤ 8 * rate p := by
  obtain ⟨ht,hu⟩ := rate_bounds hp
  have h1 := half_row (s := s.filter fun j => j < i) (i := i) ht.le hu
    (fun j hj => (mem_filter.mp hj).2.ne') (by
      intro j hj k hk e
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      simp only [Nat.dist] at e; omega)
  have h2 := half_row (s := s.filter fun j => i < j) (i := i) ht.le hu
    (fun j hj => (mem_filter.mp hj).2.ne) (by
      intro j hj k hk e
      have hj' := (mem_filter.mp hj).2
      have hk' := (mem_filter.mp hk).2
      simp only [Nat.dist] at e; omega)
  rw [show 8 * rate p = 4 * rate p + 4 * rate p by ring]
  refine le_trans ?_ (add_le_add h1 h2)
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  unfold off primeK rate
  rcases lt_trichotomy i j with h|h|h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]
#print axioms row

end
end GN53.Full.Freq

end AuditFreqIter

section AuditFreqLocal

namespace GN53.Full.Freq
open Finset
noncomputable section
variable {ι : Type*} {s : Finset ι} {K : ι → ι → ℝ} {x : ι → ℝ}
    {w r z A ε : ℝ}

/-- The diagonal is removed from K. y retains all coordinates except the
largest one. We keep the Young parameter free for the two regimes. -/
theorem off_diag [DecidableEq ι] (h : ι)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hd : K h h = 0)
    (hw : 0 ≤ w) (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ w)
    (ht : ∑ i ∈ s, (x i)^2 ≤ 1)
    (hm : ∑ i ∈ s.erase h, (x i)^2 ≤ r)
    (z : ℝ) :
    z * (∑ i ∈ s, ∑ j ∈ s, K i j * (x i * x j)) ≤ w * (r + z^2) := by
  let y := fun i => if i = h then 0 else x i
  let f := fun i j => K i j * ((y i)^2 + z^2 * (x j)^2)
  have hy : ∑ i ∈ s, (y i)^2 ≤ r := by
    have e : (∑ i ∈ s.erase h, (y i)^2) = ∑ i ∈ s, (y i)^2 := by
      by_cases hh : h ∈ s
      · have hyh : (y h)^2 = 0 := by simp [y]
        refine Eq.trans ?_ (sum_erase_add s (fun i => (y i)^2) hh)
        change _ = (∑ i ∈ s.erase h, (y i)^2) + (y h)^2
        rw [hyh,add_zero]
      · rw [erase_eq_of_notMem hh]
    rw [← e]
    refine le_trans (sum_le_sum fun i hi => ?_) hm
    simp [y,(mem_erase.mp hi).1]
  have aux (a : ι → ℝ) :
      ∑ i ∈ s, ∑ j ∈ s, K i j * (a i)^2 ≤ w * ∑ i ∈ s, (a i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have hf : ∑ i ∈ s, ∑ j ∈ s, f i j ≤ w * (r + z^2) := by
    simp only [f, mul_add, sum_add_distrib]
    have e : (∑ i ∈ s, ∑ j ∈ s, K i j * (z^2 * (x j)^2)) =
        z^2 * ∑ i ∈ s, ∑ j ∈ s, K i j * (x i)^2 := by
      rw [sum_comm]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring
    rw [e]
    nlinarith only [(aux y).trans (mul_le_mul_of_nonneg_left hy hw),
      mul_le_mul_of_nonneg_left ((aux x).trans (mul_le_mul_of_nonneg_left ht hw)) (sq_nonneg z)]
  have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      2 * (z * (K i j * (x i * x j))) ≤ f i j + f j i := by
    unfold f
    rw [hs j i]
    by_cases ei : i = h
    · by_cases ej : j = h
      · simp [ei,ej,hd]
      · have ey : y j = x j := by simp [y,ej]
        rw [ey]
        nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (x j - z*x i)),
          mul_nonneg (hn i hi j hj) (sq_nonneg (y i)), mul_nonneg (hn i hi j hj) (sq_nonneg (z*x j))]
    · have ey : y i = x i := by simp [y,ei]
      rw [ey]
      nlinarith only [mul_nonneg (hn i hi j hj) (sq_nonneg (x i - z*x j)),
        mul_nonneg (hn i hi j hj) (sq_nonneg (y j)), mul_nonneg (hn i hi j hj) (sq_nonneg (z*x i))]
  have hsum := sum_le_sum fun i hi => sum_le_sum (hp i hi)
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have he : (∑ i ∈ s, ∑ j ∈ s, f j i) = ∑ i ∈ s, ∑ j ∈ s, f i j := sum_comm
  rw [he] at hsum
  linarith only [hsum,hf]

#print axioms off_diag
/-- Local factor for a large prime. In the first regime the diagonal
deficit absorbs the entire off-diagonal sum. In the second it absorbs
all but a quadratic error. -/
theorem local_factor [DecidableEq ι] (h : ι)
    (hn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i) (hd : K h h = 0)
    (hw : 0 < w) (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ w)
    (ht : ∑ i ∈ s, (x i)^2 ≤ 1)
    (hm : ∑ i ∈ s.erase h, (x i)^2 ≤ r)
    (hA : 0 < A)
    (gap : ((∑ i ∈ s, (x i)^2) + ε*r/4 ≤ 1 ∧ 0 < r ∧ 8*w ≤ ε*Real.sqrt r) ∨
      (∑ i ∈ s, (x i)^2) + A*r/4 ≤ 1) :
    (∑ i ∈ s, (x i)^2) + (∑ i ∈ s, ∑ j ∈ s, K i j * (x i * x j)) ≤ 1 + 4*w^2/A := by
  have hbound := off_diag h hn hs hd hw.le hr ht hm
  rcases gap with ⟨hg,hp,he⟩|hg
  · have hz := Real.sqrt_pos.mpr hp
    have hh := hbound (Real.sqrt r)
    rw [Real.sq_sqrt hp.le] at hh
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 4*w^2/A))
    apply le_of_mul_le_mul_left _ hz
    linarith only [hh, mul_le_mul_of_nonneg_right he hp.le, mul_le_mul_of_nonneg_left hg hz.le]
  · have hh := hbound (4*w/A)
    field_simp at hh ⊢
    linarith only [hh, mul_le_mul_of_nonneg_left hg hA.le]

#print axioms local_factor
/-- Input x_i^2 = p_i^(1+ε) for the diagonal. -/
theorem diagonal_gap [DecidableEq ι] {p : ι → ℝ} {b : ℝ} {h : ι}
    (hh : h ∈ s) (hp : ∀ i ∈ s, 0 ≤ p i) (ht : ∑ i ∈ s, p i = 1)
    (he : 0 ≤ ε) (hx : ∀ i ∈ s, (x i)^2 = p i ^ (1 + ε))
    (hb : ∀ i ∈ s.erase h, p i ≤ b) (ha : b^ε ≤ 1 - A/4) :
    (∑ i ∈ s, (x i)^2) + A * (∑ i ∈ s.erase h, p i)/4 ≤ 1 := by
  have hu : p h ≤ 1 := (single_le_sum hp hh).trans_eq ht
  have hh' : (x h)^2 ≤ p h := by
    rw [hx h hh,Real.rpow_add_of_nonneg (hp h hh) (by norm_num) he, Real.rpow_one]
    exact mul_le_of_le_one_right (hp h hh) (Real.rpow_le_one (hp h hh) hu he)
  have hr : (∑ i ∈ s.erase h, (x i)^2) ≤ (∑ i ∈ s.erase h, p i) * (1 - A/4) := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hi' := (mem_erase.mp hi).2
    rw [hx i hi', Real.rpow_add_of_nonneg (hp i hi') (by norm_num) he, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (hp i hi') (hb i hi) he).trans ha)
      (hp i hi')
  have e := sum_erase_add s p hh
  rw [ht] at e
  rw [← sum_erase_add s (fun i => (x i)^2) hh]
  linarith only [hh', hr, e]

#print axioms diagonal_gap
end
end GN53.Full.Freq

end AuditFreqLocal

section AuditFreqFactor


namespace GN53.Full.Freq
noncomputable section
open Finset

def Sufficient (M : ℕ) (ε : ℝ) (p : ℕ) (L : ℝ) : Prop :=
  1 + 16*rate p ≤ L ∨
    ∃ b : ℝ, 0 < b ∧ 64*rate p ≤ ε*Real.sqrt b ∧ 1 ≤ L ∧
      (b < 1/(M:ℝ) ∨ ∃ A : ℝ, 0 < A ∧ b^ε ≤ 1 - A/4 ∧ 1 + 256*(rate p)^2/A ≤ L)

lemma off_symm (p i j : ℕ) : off p i j = off p j i := by
  simp [off,primeK,Nat.dist_comm i j,eq_comm]

lemma off_nn (p i j : ℕ) : 0 ≤ off p i j := by
  unfold off primeK; split <;> positivity

lemma factor {M p : ℕ} {ε L : ℝ} (hp : p.Prime) (hM : 0 < M)
    (he : 0 < ε) (hh : (1/2:ℝ)^ε ≤ 1-ε/4) (hc : Sufficient M ε p L) :
    Factor M ε p L := by
  intro I y hy hsum
  have hn : I.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hsum
  obtain ⟨h,hI,hh'⟩ := exists_max_image I y hn
  let x := fun i => Real.sqrt (y i ^ (1+ε))
  have hyp (i) (hi : i ∈ I) : 0 ≤ y i := le_trans (by positivity) (hy i hi)
  have hx (i) (hi : i ∈ I) : (x i)^2 = y i ^ (1+ε) :=
    Real.sq_sqrt (Real.rpow_nonneg (hyp i hi) _)
  have hle (i) (hi : i ∈ I) : (x i)^2 ≤ y i := by
    have hi' := hyp i hi
    rw [hx i hi,Real.rpow_add_of_nonneg hi' (by norm_num) he.le,Real.rpow_one]
    exact mul_le_of_le_one_right hi' (Real.rpow_le_one hi' ((single_le_sum hyp hi).trans_eq hsum) he.le)
  let r := ∑ i ∈ I.erase h, y i
  have ht : ∑ i ∈ I, (x i)^2 ≤ 1 := (sum_le_sum hle).trans_eq hsum
  have hm : ∑ i ∈ I.erase h, (x i)^2 ≤ r :=
    sum_le_sum fun i hi => hle i (mem_erase.mp hi).2
  have e : r + y h = 1 := (sum_erase_add I y hI).trans hsum
  have hy' (i) (hi : i ∈ I.erase h) : y i ≤ r :=
    single_le_sum (fun j hj => hyp j (mem_erase.mp hj).2) hi
  have hhalf : ∀ i ∈ I.erase h, y i ≤ 1/2 :=
    fun i hi => by linarith [hy' i hi,hh' i (mem_erase.mp hi).2]
  have gap := diagonal_gap hI hyp hsum he.le hx hhalf hh
  have d : ∀ i j, primeK p i j * (x i * x j) =
      (if i = j then (x i)^2 else 0) + off p i j * (x i * x j) := by
    intro i j
    by_cases hij : i = j
    · simp [hij,primeK,off,sq]
    · simp [hij,off]
  change (∑ i ∈ I, ∑ j ∈ I, primeK p i j * (x i * x j)) ≤ L
  have diag : (∑ i ∈ I, if i ∈ I then (x i)^2 else 0) = ∑ i ∈ I, (x i)^2 :=
    sum_congr rfl fun _ hi => ite_eq_left hi
  simp only [d,sum_add_distrib,sum_ite_eq,diag]
  have hw := (rate_bounds hp).1
  have hbd := off_diag h (fun i _ j _ => off_nn p i j) (off_symm p) (by simp [off])
    (by positivity : 0 ≤ 8*rate p) (fun i _ => row hp I i) ht hm
  rcases hc with hc|⟨b,hb,hscale,hL,hc⟩
  · have hh1 := hbd 1
    have hr1 : r ≤ 1 := by linarith [hyp h hI]
    linarith only [ht,hc,hh1,mul_le_mul_of_nonneg_left hr1 hw.le]
  by_cases hr : b ≤ r
  · have hrp := hb.trans_le hr
    have hh2 := hbd (Real.sqrt r)
    rw [Real.sq_sqrt hrp.le] at hh2
    have hu := hscale.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr) he.le)
    refine le_trans ?_ hL
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hrp)
    linarith only [hh2,mul_le_mul_of_nonneg_right hu hrp.le,
      mul_le_mul_of_nonneg_left gap (Real.sqrt_nonneg r)]
  rcases hc with hc|⟨A,hA,ha,hc⟩
  · have hzero : ∀ i ∈ I, i = h := by
      intro i hi
      by_contra ne
      exact hr (hc.le.trans ((hy i hi).trans (hy' i (mem_erase.mpr ⟨ne,hi⟩))))
    have h0 : I = {h} := by
      ext i
      rw [mem_singleton]
      exact ⟨hzero i, fun e => e.symm ▸ hI⟩
    have hh0 : (∑ i ∈ I, ∑ j ∈ I, off p i j * (x i * x j)) = 0 := by simp [h0,off]
    rw [hh0,add_zero]
    exact ht.trans hL
  · have hgap := diagonal_gap hI hyp hsum he.le hx
      (fun i hi => (hy' i hi).trans (le_of_not_ge hr)) ha
    have hh3 := local_factor (ε := ε) h (fun i _ j _ => off_nn p i j) (off_symm p)
      (by simp [off]) (by positivity : 0 < 8*rate p) (fun i _ => row hp I i)
      ht hm hA (Or.inr hgap)
    rw [show 4 * (8 * rate p)^2 = 256*(rate p)^2 by ring] at hh3
    exact hh3.trans hc
#print axioms factor

end
end GN53.Full.Freq

end AuditFreqFactor

section AuditPeel


namespace GN53.Full.Peel
open Finset Freq Real
noncomputable section

variable {M p : ℕ} {ε R S : ℝ}

lemma deficit {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
    (h : x ≤ -log b * ε) : b ^ ε ≤ 1 - (4*x/(1+x))/4 := by
  rw [Real.rpow_def_of_pos hb, show 1 - (4*x/(1+x))/4 = (1+x)⁻¹ by field_simp; ring]
  rw [← neg_neg (log b * ε), Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
  linarith [Real.add_one_le_exp (-(log b * ε))]

lemma half (he : 0 < ε) (hu : ε ≤ 1) : (1/2:ℝ)^ε ≤ 1-ε/4 := by
  have h : (1/2:ℝ) ≤ -log (1/2) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)]
  refine (deficit (ε := ε) (b := 1/2) (by norm_num) (by positivity : 0 < 1/2*ε)
    (mul_le_mul_of_nonneg_right h he.le)).trans ?_
  field_simp
  nlinarith

def weight (ε R S : ℝ) (p : ℕ) : ℝ :=
  if (p:ℝ) ≤ S then 16 * rate p
  else 64 / (p:ℝ) * (1 + 1 / (ε * log (p/R)))

def primes (M : ℕ) (R : ℝ) : Finset ℕ := Nat.primesLE ⌊R*M⌋₊

lemma scale (he : 0 < ε) (hR : 4096 ≤ ε^2 * R) (hr : 0 < R) :
    64 * rate p ≤ ε * √(R / p) := by
  have h : 64 ≤ ε * √R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr.le]
    norm_num
    exact hR
  rw [Real.sqrt_div hr.le, ← mul_div_assoc, rate, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma large (he : 0 < ε) (hR : 4096 ≤ ε^2 * R) (hr : 0 < R) (hS : R ≤ S) : Sufficient M ε p (1 + weight ε R S p) := by
  unfold weight
  split
  · exact Or.inl le_rfl
  next h =>
    have hpr : R < p := hS.trans_lt (lt_of_not_ge h)
    have hpp : (0:ℝ) < p := hr.trans hpr
    let x := ε * log (p/R)
    have hx : 0 < x := mul_pos he (log_pos ((one_lt_div hr).mpr hpr))
    refine Or.inr ⟨R/p, by positivity, scale he hR hr, ?_, Or.inr
      ⟨4*x/(1+x), by positivity, deficit (by positivity) hx ?_, ?_⟩⟩
    · change 1 ≤ 1 + 64 / (p:ℝ) * (1 + 1 / x)
      exact le_add_of_nonneg_right (by positivity)
    · unfold x
      rw [log_div hpp.ne' hr.ne', log_div hr.ne' hpp.ne']
      exact le_of_eq (by ring)
    · have e : (rate p)^2 = 1 / (p:ℝ) := by
        rw [rate,div_pow,one_pow,Real.sq_sqrt hpp.le]
      rw [e]
      change 1 + 256 * (1 / (p:ℝ)) / (4*x/(1+x)) ≤ 1 + 64 / (p:ℝ) * (1 + 1/x)
      exact le_of_eq (by field_simp; ring)

#print axioms large
end
end GN53.Full.Peel

end AuditPeel

section AuditPeelSlab

namespace GN53.Full.Peel
open Finset Real
noncomputable section

lemma log_sum (n : ℕ) (hn : 0 < n) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ n) :
    ∑ p ∈ s, log p / (p:ℝ) ≤ 2 * log n := by
  let m := n.factorial
  have hm : 0 < m := Nat.factorial_pos _
  have sub : s ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hs p hp).1, Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2, hm.ne'⟩
  have eq : log m = ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * log p := by
    have e : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ) ^ m.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
    have nz : ∀ p ∈ m.primeFactors, (p:ℝ) ^ m.factorization p ≠ 0 := by
      intro p hp
      have := (Nat.mem_primeFactors.mp hp).1.pos
      positivity
    rw [e,Real.log_prod nz]
    simp only [Real.log_pow]
  have hlog : log m ≤ (n:ℝ) * log n := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.factorial_le_pow n
  have aux : ∑ p ∈ s, (m.factorization p : ℝ) * log p ≤ (n:ℝ) * log n := by
    rw [eq] at hlog
    exact (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ =>
      mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos)))).trans hlog
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  rw [mul_left_comm (n:ℝ) 2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left aux (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hpr,hpn⟩ := hs p hp
  have dp := hpr.pos
  have he : n / p ≤ m.factorization p := by
    dsimp [m]
    rw [Nat.factorization_factorial hpr (show Nat.log p n < Nat.log p n + 2 by omega)]
    have h1 : 1 ∈ Ico 1 (Nat.log p n + 2) := by simp
    simpa using (single_le_sum (f := fun i => n / p^i) (fun i _ => Nat.zero_le _) h1)
  have hh : n ≤ 2 * m.factorization p * p := by
    have h1 := Nat.div_pos hpn dp
    have h2 := Nat.mod_lt n dp
    have h3 := Nat.mod_add_div n p
    have h4 := Nat.mul_le_mul_right p (show n/p + 1 ≤ 2 * m.factorization p by omega)
    rw [Nat.add_mul,one_mul,Nat.mul_comm (n / p) p] at h4
    omega
  have hd : (n:ℝ)/p ≤ 2 * (m.factorization p:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hh)
  rw [← mul_assoc 2, show (n:ℝ)*(log p / p) = (n:ℝ)/p * log p by ring]
  exact mul_le_mul_of_nonneg_right hd (Real.log_nonneg (by exact_mod_cast dp))

lemma slab {X : ℝ} (hX : 1 < X) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ X < p ∧ (p:ℝ) ≤ X^2) :
    ∑ p ∈ s, 1 / (p:ℝ) ≤ 4 := by
  let n := ⌊X^2⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr (by nlinarith)
  have hlog := log_sum n hn s (fun p hp => ⟨(hs p hp).1,Nat.le_floor (hs p hp).2.2⟩)
  have hl := Real.log_le_log (show 0 < (n:ℝ) by positivity) (Nat.floor_le (sq_nonneg X))
  rw [Real.log_pow] at hl
  apply le_of_mul_le_mul_left _ (Real.log_pos hX)
  rw [mul_sum]
  refine le_trans (sum_le_sum fun p hp => ?_) (hlog.trans (by push_cast at hl; linarith))
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (hs p hp).2.1.le) (by positivity)

#print axioms slab
end
end GN53.Full.Peel

end AuditPeelSlab

section AuditPeelProduct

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

end AuditPeelProduct

section AuditPeelTail


namespace GN53.Full.Peel
open Finset Real Freq
noncomputable section
variable {ε R S X : ℝ}

/-- Doubling the logarithm of the lower endpoint doubles at least
the logarithmic distance from the reference scale R. -/
theorem tail (he : 0 < ε) (hr : 1 ≤ R) (hs : R < S) (k : ℕ)
    (hx : S ≤ X) (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p ∧ X < p ∧ (p:ℝ) ≤ X^(2^k : ℕ)) :
    ∑ p ∈ s, weight ε R S p ≤ 256*k + 512 / (ε * log (X/R)) := by
  have hr' : 0 < R := by linarith
  induction k generalizing X s with
  | zero =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr fun p h =>
      (hp p h).2.1.not_ge (by simpa using (hp p h).2.2)
    have hl := log_pos ((one_lt_div hr').mpr (hs.trans_le hx))
    rw [e,sum_empty]
    positivity
  | succ k ih =>
    have hX : 1 < X := by linarith
    have hX' : 0 < X := by linarith
    have hl := log_pos ((one_lt_div hr').mpr (hs.trans_le hx))
    have hq : 2 * log (X/R) ≤ log (X^2/R) := by
      rw [log_div hX'.ne' hr'.ne', log_div (by positivity) hr'.ne', log_pow]
      push_cast
      linarith [log_nonneg hr]
    have hpart := slab hX (s.filter fun p => (p:ℝ) ≤ X^2) (by
      intro p h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      exact ⟨(hp p ha).1,(hp p ha).2.1,hb⟩)
    have htail := ih (X := X^2) (by nlinarith) (s.filter fun p => ¬(p:ℝ) ≤ X^2) (by
      intro p h
      obtain ⟨ha,hb⟩ := mem_filter.mp h
      refine ⟨(hp p ha).1,lt_of_not_ge hb,?_⟩
      rw [← pow_mul,← pow_succ']
      exact (hp p ha).2.2)
    have hdiv : 512 / (ε * log (X^2/R)) ≤ 256 / (ε * log (X/R)) := by
      rw [div_le_div_iff₀ (mul_pos he (by linarith)) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hq he.le]
    rw [← sum_filter_add_sum_filter_not s (fun p => (p:ℝ) ≤ X^2)]
    have h := mul_le_mul_of_nonneg_left hpart
      (show 0 ≤ 64 * (1 + 1 / (ε * log (X/R))) by positivity)
    rw [mul_sum] at h
    refine le_trans (add_le_add (le_trans ?_ h) htail) ?_
    · refine sum_le_sum fun p hp' => ?_
      have hu := (hp p (mem_filter.mp hp').1).2.1
      have e : ¬(p:ℝ) ≤ S := (hx.trans_lt hu).not_ge
      rw [weight,ite_eq_right e]
      have hlog := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hu.le hr'.le)
      have hb := one_div_le_one_div_of_le (mul_pos he hl) (mul_le_mul_of_nonneg_left hlog he.le)
      refine (mul_le_mul_of_nonneg_left (add_le_add_right hb 1)
        (show 0 ≤ 64 / (p:ℝ) by positivity)).trans_eq ?_
      ring
    · push_cast
      simp only [div_eq_mul_inv] at hdiv ⊢
      linarith only [hdiv]

#print axioms tail

lemma root_step {a b : ℝ} (ha : 0 ≤ a) (he : a + 1 = b) :
    2 * √a + 1/√b ≤ 2 * √b := by
  have hb : 0 < b := by linarith
  have h := Real.sqrt_le_sqrt (show a ≤ b by linarith)
  have h' := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h)
  rw [add_comm, ← le_sub_iff_add_le,div_le_iff₀ (Real.sqrt_pos.mpr hb)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb.le]

lemma roots (s : Finset ℕ) (hs : ∀ p ∈ s, 0 < p) :
    ∑ p ∈ s, rate p ≤ 2 * √(s.card : ℝ) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm : m ∈ s := max'_mem s h
      have sub : s ⊆ Icc 1 m := fun p hp => mem_Icc.mpr ⟨hs p hp,le_max' s p hp⟩
      have hc : s.card ≤ m := by simpa using card_le_card sub
      have he : ((s.erase m).card:ℝ) + 1 = s.card := by exact_mod_cast card_erase_add_one hm
      have hn : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr h
      rw [← sum_erase_add s rate hm]
      refine le_trans (add_le_add (ih _ (erase_ssubset hm)
        (fun p hp => hs p (mem_erase.mp hp).2)) ?_) (root_step (by positivity) he)
      exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn) (Real.sqrt_le_sqrt (by exact_mod_cast hc))
    · simp [not_nonempty_iff_eq_empty.mp h]

#print axioms roots
end
end GN53.Full.Peel

end AuditPeelTail

section AuditPeelBound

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

end AuditPeelBound

section AuditPeelGrowth

namespace GN53.Full.Peel
open Finset Real Freq Filter
noncomputable section

lemma count_small {C a : ℝ} (hC : 0 < C) (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, 32 * √(Nat.primeCounting ⌊C*t⌋₊ : ℝ) ≤ a * √(t:ℝ) := by
  have ht : Tendsto (fun t : ℕ => C*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hC
  have hg := (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (1024 * (log 4 + 1) * C / a^2))
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le
    (show (0:ℝ) < 1 by norm_num)),hg,ht.eventually (eventually_gt_atTop 1)] with t hp hu hv
  change 1024 * (log 4 + 1) * C / a^2 ≤ log (C*t) at hu
  have hl := log_pos hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hp (sq_nonneg (32:ℝ))).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hu)
    (Nat.cast_nonneg (α := ℝ) t)]

lemma layers_small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ t : ℕ in atTop, 256 * ((Nat.log 2 t + 1 : ℕ):ℝ) ≤ a * √(t:ℝ) := by
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound
    (show 0 < a * log 2 / 512 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 2] with t ht ht'
  have hlt : (2:ℝ) ≤ t := by exact_mod_cast ht'
  have hpow : (2:ℝ)^Nat.log 2 t ≤ t := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : t ≠ 0)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have hl' := Real.log_le_log (by norm_num) hlt
  rw [Real.norm_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ t)),
    Real.norm_of_nonneg (by positivity),← Real.sqrt_eq_rpow] at ht
  apply le_of_mul_le_mul_left _ h2
  push_cast
  linarith only [ht,hl,hl']

#print axioms count_small
#print axioms layers_small
end
end GN53.Full.Peel

end AuditPeelGrowth

section AuditPeelFinal

namespace GN53.Full.Peel
open Real Freq Filter
noncomputable section

/-- For every prescribed positive coefficient, the same coefficient works
uniformly for all sets of at most B^t distinct positive integers, eventually. -/
theorem eventual_bound {B : ℕ} (hb : 1 < B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t : ℕ in atTop, Bound (B^t) (exp (η * √(t:ℝ))) := by
  have hb' : (1:ℝ) < B := by exact_mod_cast hb
  have hlog := Real.log_pos hb'
  let a := η / 4
  let d := a / log B
  let C := 4096 / d^2
  let D := exp (512 / (a*d)) * C
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  have hc : 0 < C := by unfold C; positivity
  have hcd : C < D := lt_mul_of_one_lt_left hc (Real.one_lt_exp_iff.mpr (by positivity))
  have hD := hc.trans hcd
  have hu : Tendsto (fun t : ℕ => C*t) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [count_small hD ha,layers_small ha,hu.eventually (eventually_ge_atTop (B:ℝ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d^2)),eventually_gt_atTop 0]
      with t hcount hk hbase ht ht'
  have htp : (0:ℝ) < t := by exact_mod_cast ht'
  have hrs := mul_lt_mul_of_pos_right hcd htp
  have hcr : 1 ≤ C * t := hb'.le.trans hbase
  have hds := hcr.trans hrs.le
  have hsq := Real.sq_sqrt htp.le
  have hrt := Real.sqrt_pos.mpr htp
  have h1 : d / √(t:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hrt,one_mul]
    exact le_of_sq_le_sq (le_trans ht hsq.ge) hrt.le
  have h2 : 4096 ≤ (d / √(t:ℝ))^2 * (C*t) := by
    rw [div_pow,hsq]
    unfold C
    exact le_of_eq (by field_simp)
  have h3 : C * t * ((B^t:ℕ):ℝ) ≤ (D*t) ^ (2^(Nat.log 2 t + 1) : ℕ) := by
    rw [Nat.cast_pow]
    calc
      _ ≤ D*t * (D*t)^t := mul_le_mul hrs.le
          (pow_le_pow_left₀ (by positivity) (le_trans hbase hrs.le) _) (by positivity) (by positivity)
      _ = (D*t)^(t+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hds (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) t)
  have h := explicit_bound (pow_pos (by omega : 0 < B) t) (div_pos hd hrt)
    h1 h2 hcr hrs h3
  have first : d / √(t:ℝ) * log ((B^t:ℕ):ℝ) = a * √(t:ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    unfold d
    field_simp [hlog.ne']
    nlinarith
  have last : 512 / (d / √(t:ℝ) * log (D*t/(C*t))) = a * √(t:ℝ) := by
    have e : D*t/(C*t) = exp (512 / (a*d)) := by
      unfold D
      rw [mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
    rw [e,Real.log_exp]
    field_simp
  intro s hp hm
  refine (h s hp hm).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
  unfold loss
  rw [first,last,show η = 4*a by unfold a; ring]
  linarith only [hcount,hk]

#print axioms eventual_bound
end
end GN53.Full.Peel

end AuditPeelFinal

section AuditParallelCount

namespace GN53.Full.Parallel
noncomputable section
open Finset Project
open scoped Classical

variable {Y : Finset ℝ} {u : ℝ} {a b : ℝ → ℤ} {x : ℝ}

lemma fiber (hs : spaced Y) (hu : 1/8 ≤ u) (hx : 0 < a x)
    (hb : ∀ y ∈ Y, 0 < a y ∧ a y ≤ 6*a x)
    (hr : ∀ y ∈ Y, |(a y:ℝ)-u*y| ≤ 1/2) {r : ℕ} (hp : 0 < r) :
    (Y.filter fun y => num (a x) (a y) = r).card ≤ 63*r := by
  let t := fun y => 8*(u*y - a y + 1/2)
  have ht (y) (hy : y ∈ Y) : 0 ≤ t y ∧ t y ≤ 8 := by
    unfold t
    constructor <;> linarith [(abs_le.mp (hr y hy)).1, (abs_le.mp (hr y hy)).2]
  let f := fun y => (num (a y) (a x),⌊t y⌋₊)
  refine le_trans (b := ((range (6*r+1)) ×ˢ (range 9)).card) ?_ (by simp; omega)
  apply card_le_card_of_injOn f
  · intro y hy
    obtain ⟨hy,e⟩ := mem_filter.mp hy
    have eq := (reduce_ratio hx (hb y hy).1).2.2.2
    rw [e] at eq
    have h : (num (a y) (a x) : ℤ) ≤ 6*r := by
      apply le_of_mul_le_mul_right _ hx
      rw [← eq]
      nlinarith [(hb y hy).2]
    exact mem_product.mpr ⟨mem_range.mpr (by change num (a y) (a x) < 6*r+1; omega),mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_le_of_le (by norm_num; exact (ht y hy).2)))⟩
  intro y hy z hz he
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hz,ez⟩ := mem_filter.mp hz
  have eq := (reduce_ratio hx (hb y hy).1).2.2.2
  have eq' := (reduce_ratio hx (hb z hz).1).2.2.2
  have h1 : num (a y) (a x) = num (a z) (a x) := congrArg Prod.fst he
  have h2 : ⌊t y⌋₊ = ⌊t z⌋₊ := congrArg Prod.snd he
  rw [ey,h1] at eq
  rw [ez] at eq'
  have ea := mul_left_cancel₀ (by positivity : (r:ℤ) ≠ 0) (eq.trans eq'.symm)
  have e := Nat.floor_le (ht y hy).1
  have e' := Nat.lt_floor_add_one (t y)
  rw [h2] at e e'
  have es : |t y-t z| < 1 := abs_lt.mpr
    ⟨by linarith [Nat.lt_floor_add_one (t z)], by linarith [Nat.floor_le (ht z hz).1]⟩
  unfold t at es
  rw [ea,show 8 * (u*y-(a z:ℝ)+1/2) - 8 * (u*z-(a z:ℝ)+1/2) =
    (8*u)*(y-z) by ring,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 8*u)] at es
  by_contra hne
  exact es.not_ge (one_le_mul_of_one_le_of_one_le (by linarith) (hs y hy z hz hne))

def charge (H : ℕ) (f : ℕ → ℝ) (A C : ℤ) :=
  ∑ r ∈ Icc 1 H, if (r:ℤ) ∣ A ∧ (r:ℤ) ∣ C then (r:ℝ)*f r else 0

lemma charge_nn (H : ℕ) {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) (A C : ℤ) :
    0 ≤ charge H f A C := by
  apply sum_nonneg
  intro r _
  split
  · exact mul_nonneg (by positivity) (hf r)
  · exact le_rfl

theorem row (hs : spaced Y) (hu : 1/8 ≤ u) (hx : 0 < a x)
    (hb : ∀ y ∈ Y, 0 < a y ∧ a y ≤ 6*a x)
    (hr : ∀ y ∈ Y, |(a y:ℝ)-u*y| ≤ 1/2) {H : ℕ}
    (hH : ∀ y ∈ Y, Cond.freq a b x y = 0 → num (a x) (a y) ≤ H)
    {f : ℕ → ℝ} (hf : ∀ r, 0 ≤ f r) :
    (∑ y ∈ Y, if Cond.freq a b x y = 0 then f (num (a x) (a y)) else 0) ≤
      63 * charge H f (a x) (b x) := by
  let S := Y.filter fun y => Cond.freq a b x y = 0
  have hm : ∀ y ∈ S, num (a x) (a y) ∈ Icc 1 H := by
    intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_Icc.mpr ⟨(reduce_ratio hx (hb y hy).1).1,hH y hy h⟩
  rw [← sum_filter,← sum_fiberwise_of_maps_to hm]
  unfold charge
  rw [mul_sum]
  apply sum_le_sum
  intro r h
  rw [sum_congr (s₂ := S.filter fun y => num (a x) (a y) = r)
    (g := fun _ => f r) rfl (fun y hy => congrArg f (mem_filter.mp hy).2),sum_const,nsmul_eq_mul]
  split
  · have hcard : (S.filter fun y => num (a x) (a y) = r).card ≤ 63*r :=
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (fiber hs hu hx hb hr (mem_Icc.mp h).1)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf r)
  next hn =>
    have e : (S.filter fun y => num (a x) (a y) = r) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      obtain ⟨hy,ey⟩ := mem_filter.mp hy
      obtain ⟨hy,eq⟩ := mem_filter.mp hy
      exact hn (ey ▸ divides hx (hb y hy).1 eq)
    simp [e]

#print axioms row
end
end GN53.Full.Parallel


end AuditParallelCount

section AuditParallelLaw

namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical

def slope (z : ℝ) := (z+1)/8
def mark (z x : ℝ) := rounded (slope z * x)
def hit (x : ℝ) (r : ℕ) (z : ℝ) := ind ((r:ℤ) ∣ mark z x)
lemma hit_int (x : ℝ) (r : ℕ) : Integrable (hit x r) Torus.unit := by
  refine Torus.integr ?_ ?_
  · exact (measurable_of_countable (fun n : ℤ => ind ((r:ℤ) ∣ n))).comp
      (Int.measurable_floor.comp (show Measurable (fun z => slope z*x+1/2) by
        unfold slope; fun_prop))
  intro z
  unfold hit ind
  split <;> norm_num

theorem hit_bound {x : ℝ} (hx : 8 ≤ x) {r : ℕ} (hr : 0 < r) :
    (∫ z, hit x r z ∂Torus.unit) ≤ 8/(r:ℝ) := by
  have xp : 0 < x := by linarith
  have rp : (0:ℝ) < r := by positivity
  let I := Icc 1 ⌊x/r⌋₊
  let S := fun n : ℕ => Set.Ico ((8*(r:ℝ)*n-4)/x-1) ((8*(r:ℝ)*n+4)/x-1)
  let F := fun n : ℕ => (S n).indicator (1 : ℝ → ℝ)
  have fi (n : ℕ) (_ : n ∈ I) : Integrable (F n) Torus.unit :=
    (integrable_const _).indicator measurableSet_Ico
  have nn (n : ℕ) (z : ℝ) : 0 ≤ F n z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have av (n : ℕ) : (∫ z, F n z ∂Torus.unit) ≤ 8/x := by
    unfold F Torus.unit
    rw [integral_indicator_one (show MeasurableSet (S n) from measurableSet_Ico),
      measureReal_restrict_apply (show MeasurableSet (S n) from measurableSet_Ico)]
    refine le_trans (b := volume.real (S n)) (measureReal_mono Set.inter_subset_left
      (by unfold S; rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)) ?_
    unfold S
    rw [Real.volume_real_Ico, max_le_iff]
    constructor
    · apply le_of_eq; ring
    · positivity
  calc
    _ ≤ ∫ z, ∑ n ∈ I, F n z ∂Torus.unit := by
      apply integral_mono_ae (hit_int _ _) (integrable_finsetSum I fi)
      unfold Torus.unit
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      obtain ⟨hz,hz'⟩ := hz
      unfold hit ind
      split
      next h =>
        obtain ⟨k,hk⟩ := h
        have h0 := Int.floor_le (slope z*x+1/2)
        have h1 := Int.lt_floor_add_one (slope z*x+1/2)
        change (mark z x:ℝ) ≤ _ at h0
        change _ < (mark z x:ℝ) + 1 at h1
        rw [hk,Int.cast_mul,Int.cast_natCast] at h0 h1
        unfold slope at h0 h1
        have kp : 0 < (k:ℝ) := by
          apply pos_of_mul_pos_right _ rp.le
          nlinarith
        have kp' : 0 < k := by exact_mod_cast kp
        have kn : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg kp'.le
        have km : k.toNat ∈ I := by
          apply mem_Icc.mpr
          refine ⟨by omega,Nat.le_floor ?_⟩
          rw [kn,le_div_iff₀ rp]
          nlinarith
        refine le_trans ?_ (single_le_sum (f := fun n => F n z) (fun n _ => nn n z) km)
        have hzS : z ∈ S k.toNat := by
          unfold S
          rw [Set.mem_Ico,kn,sub_le_iff_le_add,div_le_iff₀ xp,lt_sub_iff_add_lt,lt_div_iff₀ xp]
          constructor <;> nlinarith
        simp [F,hzS]
      exact sum_nonneg fun n _ => nn n z
    _ ≤ ∑ _n ∈ I, 8/x := by
      rw [integral_finsetSum I fi]
      exact sum_le_sum fun n _ => av n
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have h : (I.card:ℝ) ≤ x/r := by
        simpa [I,Nat.card_Icc] using (Nat.floor_le (by positivity : 0 ≤ x/r))
      exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 8/x)).trans
        (by apply le_of_eq; field_simp)

#print axioms hit_bound
end
end GN53.Full.Parallel



end AuditParallelLaw

section AuditParallelMean


namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical

def invNum (r : ℕ) : ℝ := (r:ℝ)⁻¹
def bill (R : Finset ℝ) (H : ℕ) (z : ℝ × ℝ) :=
  ∑ x ∈ R, charge H invNum (mark z.1 x) (mark z.2 x)

lemma bill_eq (R : Finset ℝ) (H : ℕ) (z : ℝ × ℝ) :
    bill R H z = ∑ x ∈ R, ∑ r ∈ Icc 1 H, hit x r z.1 * hit x r z.2 := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun r hr => ?_
  have hp : 0 < r := (mem_Icc.mp hr).1
  unfold invNum hit ind
  rw [mul_inv_cancel₀ (by positivity : (r:ℝ) ≠ 0)]
  split_ifs <;> simp_all

lemma bill_nn (R : Finset ℝ) (H : ℕ) (z : ℝ × ℝ) : 0 ≤ bill R H z :=
  sum_nonneg fun _ _ => charge_nn H (fun _ => by unfold invNum; positivity) _ _

lemma series (H : ℕ) :
    (∑ r ∈ Icc 1 H, (8/(r:ℝ))*(8/r)) ≤ 128 - 128/((H:ℝ)+1) := by
  induction H with
  | zero => norm_num
  | succ n ih =>
    have I : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
      ext k
      simp only [mem_Icc,mem_insert]
      omega
    rw [I,sum_insert (by simp)]
    push_cast
    refine (add_le_add_right ih _).trans ?_
    field_simp
    nlinarith

lemma bill_int (R : Finset ℝ) (H : ℕ) : Integrable (bill R H) Torus.square := by
  rw [funext (bill_eq R H)]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun r _ =>
    (hit_int x r).mul_prod (hit_int x r)

theorem bill_avg {R : Finset ℝ} (hR : ∀ x ∈ R, 8 ≤ x) (H : ℕ) :
    (∫ z, bill R H z ∂Torus.square) ≤ (R.card:ℝ)*128 := by
  simp_rw [bill_eq]
  unfold Torus.square
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun r _ =>
    (hit_int x r).mul_prod (hit_int x r)),← nsmul_eq_mul,← sum_const (s := R)]
  apply sum_le_sum
  intro x hx
  rw [integral_finsetSum _ (fun r _ => (hit_int x r).mul_prod (hit_int x r))]
  refine le_trans ?_ ((series H).trans (sub_le_self _ (by positivity)))
  apply sum_le_sum
  intro r hr
  rw [integral_prod_mul]
  have h := hit_bound (hR x hx) (show 0 < r from (mem_Icc.mp hr).1)
  have hn : 0 ≤ ∫ z, hit x r z ∂Torus.unit := by
    apply integral_nonneg
    intro z
    unfold hit ind
    split <;> norm_num
  exact mul_le_mul h h hn (by positivity)

#print axioms bill_avg
end
end GN53.Full.Parallel

end AuditParallelMean

section AuditParallelPool

namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical

variable {R : Finset ℝ} {z : ℝ × ℝ} {X : ℝ}

lemma bounds {u : ℝ} (hz : u ∈ Set.Ioc (0:ℝ) 1) (hX : 8 ≤ X)
    {x : ℝ} (hx : X ≤ x ∧ x ≤ 2*X) :
    0 < mark u x ∧ (mark u x).toNat ≤ ⌊2*X⌋₊ ∧
    |(mark u x:ℝ)-slope u*x| ≤ 1/2 := by
  have h : 1/8 ≤ slope u ∧ slope u ≤ 1/4 := by
    unfold slope
    constructor <;> linarith [hz.1,hz.2]
  have e : (mark u x:ℝ) ≤ slope u*x+1/2 := Int.floor_le _
  have e' : slope u*x+1/2 < (mark u x:ℝ)+1 := Int.lt_floor_add_one _
  have a : (0:ℝ) < mark u x := by nlinarith [h.1,hx.1]
  have b : 0 < mark u x := by exact_mod_cast a
  refine ⟨b,Nat.le_floor ?_,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rw [show ((mark u x).toNat:ℝ) = mark u x by exact_mod_cast Int.toNat_of_nonneg b.le]
  nlinarith [h.2,hx.1,hx.2]

def kernel (a b : ℝ → ℤ) (δ x y : ℝ) :=
  if Cond.freq a b x y = 0 then δ / (num (a x) (a y) : ℝ) else 0

theorem pool_bound (hs : spaced R) (hz : z.1 ∈ Set.Ioc (0:ℝ) 1)
    (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X)
    {S T : Finset ℝ} (hS : S ⊆ R) (hT : T ⊆ R) {δ : ℝ} (hd : 0 ≤ δ) :
    pairs (kernel (mark z.1) (mark z.2) δ) S T ≤
      δ * (63 * bill R ⌊2*X⌋₊ z) := by
  have hu : 1/8 ≤ slope z.1 := by unfold slope; linarith [hz.1]
  have h (x) (hx : x ∈ R) := bounds hz hX (hR x hx)
  have hn : ∀ r, 0 ≤ invNum r := fun _ => by unfold invNum; positivity
  let C := fun x => charge ⌊2*X⌋₊ invNum (mark z.1 x) (mark z.2 x)
  refine le_trans (b := δ * (63 * ∑ x ∈ S, C x)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => charge_nn _ hn _ _))
        (by norm_num)) hd)
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro x hx
  have hx' := hS hx
  have hb (y) (hy : y ∈ T) : 0 < mark z.1 y ∧ mark z.1 y ≤ 6*mark z.1 x := by
    refine ⟨(h y (hT hy)).1,?_⟩
    have e : (mark z.1 y:ℝ) ≤ 6*mark z.1 x := by
      nlinarith [(abs_le.mp (h y (hT hy)).2.2).2,(abs_le.mp (h x hx').2.2).1,
        (hR x hx').1,(hR y (hT hy)).2,mul_le_mul_of_nonneg_left
          (show y ≤ 2*x by linarith [(hR x hx').1,(hR y (hT hy)).2])
          (show 0 ≤ slope z.1 by linarith)]
    exact_mod_cast e
  have eq := row (b := mark z.2) (fun y hy w hw => hs y (hT hy) w (hT hw)) hu
    (h x hx').1 hb (fun y hy => (h y (hT hy)).2.2)
    (fun y hy _ => (reduce_ratio (h x hx').1 (hb y hy).1).2.1.trans (h x hx').2.1) hn
  refine le_trans ?_ (mul_le_mul_of_nonneg_left eq hd)
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  simp only [kernel,invNum,div_eq_mul_inv]
  split <;> simp

lemma box_ae : ∀ᵐ z ∂Torus.square,
    z.1 ∈ Set.Ioc (0:ℝ) 1 ∧ z.2 ∈ Set.Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ u ∂Torus.unit, u ∈ Set.Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  unfold Torus.square
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod measurableSet_Ioc)).mpr
  filter_upwards [h] with u hu
  filter_upwards [h] with v hv
  exact ⟨hu,hv⟩

theorem select (hs : spaced R) (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X)
    (hm : 0 < R.card) (P : ℝ × ℝ → Prop)
    (hi : Integrable (fun z => ind (¬ P z)) Torus.square)
    (hp : (∫ z, ind (¬ P z) ∂Torus.square) < 3/4) :
    ∃ z : ℝ × ℝ, (z.1 ∈ Set.Ioc (0:ℝ) 1 ∧ z.2 ∈ Set.Ioc (0:ℝ) 1) ∧ P z ∧
      ∀ S ⊆ R, ∀ T ⊆ R, ∀ δ : ℝ, 0 ≤ δ →
      pairs (kernel (mark z.1) (mark z.2) δ) S T ≤ δ * (32256 * R.card) := by
  let H := ⌊2*X⌋₊
  have h := bill_avg (R := R) (fun x hx => hX.trans (hR x hx).1) H
  have m : 0 < (R.card:ℝ) := by exact_mod_cast hm
  by_contra hn
  have lb : (∫ _ : ℝ × ℝ, 512*(R.card:ℝ) ∂Torus.square) ≤
      ∫ z, ind (¬ P z) * (512*(R.card:ℝ)) + bill R H z ∂Torus.square := by
    apply integral_mono_ae (integrable_const _) ((hi.mul_const _).add (bill_int R H))
    filter_upwards [box_ae] with z hz
    by_cases e : P z
    · have hbig : 512*(R.card:ℝ) ≤ bill R H z := by
        by_contra! hl
        apply hn
        refine ⟨z,hz,e,?_⟩
        intro S hS T hT δ hd
        exact (pool_bound hs hz.1 hX hR hS hT hd).trans
          (mul_le_mul_of_nonneg_left (by unfold H at hl; linarith) hd)
      simpa [ind,e] using hbig
    simpa [ind,e] using bill_nn R H z
  rw [integral_add (hi.mul_const _) (bill_int R H),integral_mul_const,integral_const] at lb
  simp only [probReal_univ,one_smul] at lb
  rw [integral_mul_const] at lb
  linarith [mul_lt_mul_of_pos_right hp m]

#print axioms select
#print axioms pool_bound
end
end GN53.Full.Parallel



end AuditParallelPool

section AuditParallelAvg

namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
variable {R S T : Finset ℝ} {X δ : ℝ}

lemma kernel_int (x y : ℝ) (hd : 0 ≤ δ) :
    Integrable (fun z : ℝ × ℝ => kernel (mark z.1) (mark z.2) δ x y) Torus.square := by
  let f := fun p : (ℤ × ℤ) × (ℤ × ℤ) =>
    if p.1.1*p.2.2-p.2.1*p.1.2 = 0 then δ / (num p.1.1 p.1.2 : ℝ) else 0
  have hm : Measurable (fun z : ℝ × ℝ =>
      ((mark z.1 x,mark z.1 y),(mark z.2 x,mark z.2 y))) := by
    unfold mark rounded slope
    fun_prop
  refine Integrable.of_bound ((measurable_of_countable f).comp hm).aestronglyMeasurable δ ?_
  apply Filter.Eventually.of_forall
  intro z
  change ‖kernel (mark z.1) (mark z.2) δ x y‖ ≤ δ
  rw [Real.norm_eq_abs]
  unfold kernel
  split
  · rw [abs_of_nonneg (by positivity)]
    by_cases h : num (mark z.1 x) (mark z.1 y) = 0
    · simp [h,hd]
    apply div_le_self hd
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  simpa using hd

theorem average (hs : spaced R) (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X)
    (hS : S ⊆ R) (hT : T ⊆ R) (hd : 0 ≤ δ) :
    (∫ z : ℝ × ℝ, pairs (kernel (mark z.1) (mark z.2) δ) S T ∂Torus.square) ≤
      δ * (8064 * R.card) := by
  let H := ⌊2*X⌋₊
  have h := bill_avg (R := R) (fun x hx => hX.trans (hR x hx).1) H
  refine le_trans (b := ∫ z, δ * (63 * bill R H z) ∂Torus.square) ?_ ?_
  · apply integral_mono_ae _ (((bill_int R H).const_mul 63).const_mul δ)
    · filter_upwards [box_ae] with z hz
      exact pool_bound hs hz.1 hX hR hS hT hd
    exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ =>
      kernel_int x y hd
  rw [integral_const_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left (by linarith) hd

#print axioms average
end
end GN53.Full.Parallel

end AuditParallelAvg

section AuditSieveGcd

namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000
variable {Ω : Type*} (p : Avg Ω) (z : Ω → Slopes) {x : ℝ} {q T : ℕ}

lemma rounded_range {u : ℝ} (hu : 1/8 ≤ u ∧ u ≤ 1/4) (hx : 8 ≤ x) :
    0 < rounded (u*x) ∧ (rounded (u*x):ℝ) ≤ x := by
  unfold rounded
  have h := Int.floor_le (u*x+1/2)
  have h' := Int.lt_floor_add_one (u*x+1/2)
  constructor
  · have : (0:ℝ) < ⌊u*x+1/2⌋ := by nlinarith [hu.1]
    exact_mod_cast this
  nlinarith [hu.2]

lemma idx {n : ℤ} (hn : 0 < n ∧ (n:ℝ) ≤ x) (hq : 0 < q) (hd : (q:ℤ) ∣ n) :
    ∃ k ∈ range ⌊x / q⌋₊, n = (q:ℤ) * ((k:ℤ)+1) := by
  obtain ⟨k,rfl⟩ := hd
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hk : 0 < k := pos_of_mul_pos_right hn.1 hq'.le
  refine ⟨k.toNat-1,mem_range.mpr ?_,by congr 1; omega⟩
  have le : k.toNat ≤ ⌊x/q⌋₊ := by
    apply Nat.le_floor
    rw [le_div_iff₀ (by positivity : (0:ℝ) < q),mul_comm]
    have he : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg hk.le
    rw [he,← Int.cast_natCast,← Int.cast_mul]
    exact hn.2
  omega

theorem multiples (hx : 8 ≤ x) (hq : 0 < q)
    (atom : ∀ i j : ℤ, p.E (fun w => ind (a (z w) x = i ∧ b (z w) x = j)) ≤ 64/x^2) :
    p.E (fun w => ind ((q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x)) ≤ 64/(q:ℝ)^2 := by
  let S := range ⌊x/q⌋₊
  let m (k : ℕ) := (q:ℤ)*((k:ℤ)+1)
  let f (k : ℕ × ℕ) (w : Ω) := ind (a (z w) x = m k.1 ∧ b (z w) x = m k.2)
  refine le_trans (b := p.E (fun w => ∑ k ∈ S ×ˢ S, f k w)) ?_ ?_
  · apply p.mono
    intro w
    by_cases h : (q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x
    · obtain ⟨i,hi,ei⟩ := idx (rounded_range (z w).hu hx) hq h.1
      obtain ⟨j,hj,ej⟩ := idx (rounded_range (z w).hv hx) hq h.2
      have hk : (i,j) ∈ S ×ˢ S := mem_product.mpr ⟨hi,hj⟩
      refine le_trans ?_ (single_le_sum (f := fun k => f k w) (fun _ _ => ind_nn _) hk)
      change a (z w) x = m i at ei
      change b (z w) x = m j at ej
      rw [show ind ((q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x) = 1 by simp [ind,h]]
      simp [f,ind,ei,ej]
    rw [show ind ((q:ℤ) ∣ a (z w) x ∧ (q:ℤ) ∣ b (z w) x) = 0 by simp [ind,h]]
    exact sum_nonneg fun _ _ => ind_nn _
  rw [p.sum _ f]
  refine (sum_le_sum (g := fun _ => 64 / x^2) (fun k _ => atom (m k.1) (m k.2))).trans ?_
  simp only [S,card_product,card_range,sum_const,nsmul_eq_mul,Nat.cast_mul]
  have xp : 0 < x := by linarith
  have d := Nat.floor_le (show 0 ≤ x/q by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) d)
    (by positivity : 0 ≤ 64 / x^2)).trans ?_
  exact le_of_eq (by field_simp)

theorem gcd_tail (hx : 8 ≤ x) (ht : 0 < T)
    (atom : ∀ i j : ℤ, p.E (fun w => ind (a (z w) x = i ∧ b (z w) x = j)) ≤ 64/x^2) :
    p.E (fun w => ind (T < Int.gcd (a (z w) x) (b (z w) x))) ≤ 64/(T:ℝ) := by
  let d (k : ℕ) := T + k + 1
  let f (k : ℕ) (w : Ω) := ind ((d k:ℤ) ∣ a (z w) x ∧ (d k:ℤ) ∣ b (z w) x)
  refine le_trans (b := p.E (fun w => ∑ k ∈ range ⌊x⌋₊, f k w)) ?_ ?_
  · apply p.mono
    intro w
    let g := Int.gcd (a (z w) x) (b (z w) x)
    change ind (T < g) ≤ _
    by_cases h : T < g
    · have hg : 0 < g := by omega
      have hga : (g:ℤ) ∣ a (z w) x := Int.gcd_dvd_left _ _
      have hgb : (g:ℤ) ∣ b (z w) x := Int.gcd_dvd_right _ _
      have hu : g ≤ ⌊x⌋₊ := by
        apply Nat.le_floor
        have h₁ : 0 < a (z w) x ∧ (a (z w) x:ℝ) ≤ x := rounded_range (z w).hu hx
        have h₂ := Int.le_of_dvd h₁.1 hga
        exact le_trans (by exact_mod_cast h₂ : (g:ℝ) ≤ a (z w) x) h₁.2
      have hk : g-T-1 ∈ range ⌊x⌋₊ := mem_range.mpr (by omega)
      have he : d (g-T-1) = g := by unfold d; omega
      refine le_trans ?_ (single_le_sum (f := fun k => f k w) (fun _ _ => ind_nn _) hk)
      simp [f,he,ind,h,hga,hgb]
    rw [show ind (T < g) = 0 by simp [ind,h]]
    exact sum_nonneg fun _ _ => ind_nn _
  rw [p.sum _ f]
  let r (k : ℕ) := (64:ℝ)/(T+k:ℝ)
  refine (sum_le_sum (g := fun k => r k - r (k+1)) ?_).trans ?_
  · intro k _
    refine (multiples p z hx (show 0 < d k by unfold d; omega) atom).trans ?_
    unfold r d
    push_cast
    have hp : (0:ℝ) < T+k := by positivity
    rw [← add_assoc (T:ℝ) (k:ℝ) 1]
    field_simp
    linarith
  rw [sum_range_sub']
  unfold r
  simp only [Nat.cast_zero,add_zero]
  exact sub_le_self _ (by positivity)

#print axioms multiples
#print axioms gcd_tail
end
end GN53.Full.Sieve

end AuditSieveGcd

section AuditSieveUniform

namespace GN53.Full.Sieve
noncomputable section
open MeasureTheory Project
open scoped Classical
set_option maxHeartbeats 1800000

def slope (r : ℝ) := (1 + max 0 (min r 1))/8

lemma inRange (r : ℝ) : 1/8 ≤ slope r ∧ slope r ≤ 1/4 := by
  unfold slope
  constructor
  · linarith [le_max_left (0:ℝ) (min r 1)]
  · linarith [show max 0 (min r 1) ≤ 1 from max_le (by norm_num) (min_le_right _ _)]

def draw (w : ℝ × ℝ) : Slopes := ⟨slope w.1,slope w.2,inRange _,inRange _⟩

def cell (x : ℝ) (i : ℤ) := Set.Icc (8*((i:ℝ)-1/2)/x - 1) (8*((i:ℝ)+1/2)/x - 1)

lemma cell_mem {x r : ℝ} {i : ℤ} (hx : 0 < x) (hr : r ∈ Set.Ioc (0:ℝ) 1)
    (hi : rounded (slope r*x) = i) : r ∈ cell x i := by
  unfold rounded slope at hi
  rw [min_eq_left hr.2,max_eq_right hr.1.le] at hi
  obtain ⟨hl,hu⟩ := Int.floor_eq_iff.mp hi
  exact ⟨sub_le_iff_le_add.mpr ((div_le_iff₀ hx).mpr (by linarith)),
    le_sub_iff_add_le.mpr ((le_div_iff₀ hx).mpr (by linarith))⟩

def pairEvent (x : ℝ) (i j : ℤ) := {w : ℝ × ℝ | a (draw w) x = i ∧ b (draw w) x = j}

lemma measurable_pair (x : ℝ) (i j : ℤ) : MeasurableSet (pairEvent x i j) := by
  unfold pairEvent a b draw slope rounded
  exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
    (measurableSet_eq_fun (by fun_prop) measurable_const)

theorem uniform_atom {x : ℝ} (hx : 0 < x) (i j : ℤ) :
    Torus.square.real (pairEvent x i j) ≤ 64/x^2 := by
  have len (k : ℤ) : volume.real (cell x k) = 8/x := by
    rw [cell,Real.volume_real_Icc]
    have he : 8*((k:ℝ)+1/2)/x - 1 - (8*((k:ℝ)-1/2)/x - 1) = 8/x := by ring
    rw [he,max_eq_left (by positivity)]
  unfold Torus.square Torus.unit
  rw [Measure.prod_restrict,measureReal_restrict_apply (measurable_pair x i j)]
  have inc : pairEvent x i j ∩ (Set.Ioc (0:ℝ) 1 ×ˢ Set.Ioc (0:ℝ) 1) ⊆
      cell x i ×ˢ cell x j := by
    intro w hw
    exact ⟨cell_mem hx hw.2.1 hw.1.1, cell_mem hx hw.2.2 hw.1.2⟩
  have hf : (volume.prod volume) (cell x i ×ˢ cell x j) ≠ ⊤ := by
    rw [Measure.prod_prod,cell,cell,Real.volume_Icc,Real.volume_Icc]
    finiteness
  refine (measureReal_mono inc hf).trans ?_
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  change volume.real (cell x i) * volume.real (cell x j) ≤ _
  rw [len,len]
  exact le_of_eq (by ring)

#print axioms uniform_atom
end
end GN53.Full.Sieve

end AuditSieveUniform

section AuditSieveSelect

namespace GN53.Full.Sieve
noncomputable section
open Finset Project
open scoped Classical
set_option maxHeartbeats 2000000
variable {Ω : Type*} (p : Avg Ω) {R : Finset ℝ}
    {N : ℝ → Finset ℝ} {B t : ℕ} {e h c g : ℝ}

lemma mean_card (f : ℝ → Ω → Prop)
    (hf : ∀ x ∈ R, p.E (fun w => ind (f x w)) ≤ c) :
    p.E (fun w => ((R.filter fun x => f x w).card:ℝ)) ≤ R.card * c := by
  have eq (w : Ω) : ((R.filter fun x => f x w).card:ℝ) =
      ∑ x ∈ R, ind (f x w) := by simp [ind]
  simp_rw [eq]
  rw [p.sum R (fun x w => ind (f x w))]
  simpa using (sum_le_sum hf)

theorem select (z : Ω → Slopes) (P : Ω → Prop)
    (hh : 0 < h)
    (conc : ∀ U ⊆ R, p.E (fun w => ind (¬ regular B t e (z w) U)) ≤ c)
    (tail : ∀ x ∈ R, p.E (fun w =>
      ind (t^12 < Int.gcd (a (z w) x) (b (z w) x))) ≤ g)
    (small : c + R.card*c/h + R.card*g/h + p.E (fun w => ind (¬ P w)) < 1) :
    ∃ w, Success B t e h (z w) R N ∧ P w := by
  let f (w : Ω) := ind (¬ regular B t e (z w) R)
  let u (w : Ω) := ((bad B t e (z w) R N).card:ℝ)
  let v (w : Ω) := ((large t (z w) R).card:ℝ)
  have hu : p.E u ≤ R.card*c := by
    refine le_trans (p.mono ?_) (mean_card p (R := R)
    (fun x w => ¬ regular B t e (z w) (Cond.neighbors N x R))
    (fun x _ => conc _ (filter_subset _ _)))
    intro w
    unfold u bad
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact hx
  have hv : p.E v ≤ R.card*g := by
    refine le_trans (p.mono ?_) (mean_card p (R := R)
    (fun x w => t^12 < Int.gcd (a (z w) x) (b (z w) x)) tail)
    intro w
    unfold v large
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    simp only [mem_filter] at hx ⊢
    exact hx
  have score : p.E (fun w => f w + u w/h + v w/h + ind (¬ P w)) < 1 := by
    rw [p.add,p.add,p.add,p.div,p.div]
    exact lt_of_le_of_lt (add_le_add
      (add_le_add (add_le_add (conc R (Subset.refl R))
        (div_le_div_of_nonneg_right hu hh.le)) (div_le_div_of_nonneg_right hv hh.le))
      le_rfl) small
  by_contra hn
  apply score.not_ge
  rw [← p.const 1]
  apply p.mono
  intro w
  have hu0 : 0 ≤ u w / h := by unfold u; positivity
  have hv0 : 0 ≤ v w / h := by unfold v; positivity
  have hf : 0 ≤ f w := ind_nn _
  have hp := ind_nn (¬ P w)
  by_cases hm : regular B t e (z w) R
  · by_cases hw : P w
    · by_cases h₁ : u w ≤ h
      · have h₂ : h < v w := lt_of_not_ge fun h₂ => hn ⟨w,⟨hm,h₁,h₂⟩,hw⟩
        linarith [(one_lt_div hh).mpr h₂]
      linarith [(one_lt_div hh).mpr (lt_of_not_ge h₁)]
    linarith [show ind (¬ P w) = 1 by simp [ind,hw]]
  linarith [show f w = 1 by simp [f,ind,hm]]

#print axioms mean_card
#print axioms select
end
end GN53.Full.Sieve

end AuditSieveSelect

section AuditSieveJoint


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

end AuditSieveJoint

section AuditParallelEvent



namespace GN53.Full.Parallel
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
variable {R : Finset ℝ} {X : ℝ} {z : ℝ × ℝ}

def good (R : Finset ℝ) (X : ℝ) (z : ℝ × ℝ) :=
  (z.1 ∈ Set.Ioc (0:ℝ) 1 ∧ z.2 ∈ Set.Ioc (0:ℝ) 1) ∧
  bill R ⌊2*X⌋₊ z ≤ 512*R.card

lemma bad_meas (R : Finset ℝ) (X : ℝ) : MeasurableSet {z | ¬ good R X z} := by
  have hm : Measurable (bill R ⌊2*X⌋₊) := by
    unfold bill
    apply Finset.measurable_fun_sum
    intro x _
    have h : Measurable (fun z : ℝ × ℝ => (mark z.1 x,mark z.2 x)) := by
      unfold mark rounded slope
      fun_prop
    exact (measurable_of_countable (fun p : ℤ × ℤ => charge ⌊2*X⌋₊ invNum p.1 p.2)).comp h
  exact ((measurableSet_Ioc.prod measurableSet_Ioc).inter
    (measurableSet_le hm measurable_const)).compl

theorem bad_prob (hX : 8 ≤ X) (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X) (hm : 0 < R.card) :
    Torus.square.real {z | ¬ good R X z} ≤ 1/4 := by
  let H := ⌊2*X⌋₊
  have h := bill_avg (R := R) (fun x hx => hX.trans (hR x hx).1) H
  let A := {z | ¬ good R X z}
  have hi : Integrable (A.indicator (1 : ℝ × ℝ → ℝ)) Torus.square :=
    (integrable_const _).indicator (bad_meas R X)
  have ub : (∫ z, A.indicator (1 : ℝ × ℝ → ℝ) z * (512*(R.card:ℝ)) ∂Torus.square) ≤
      (R.card:ℝ)*128 := by
    refine le_trans (integral_mono_ae (hi.mul_const _) (bill_int R H) ?_) h
    filter_upwards [box_ae] with z hz
    by_cases he : z ∈ A
    · rw [Set.indicator_of_mem he,Pi.one_apply,one_mul]
      exact le_of_not_ge fun hle => he ⟨hz,hle⟩
    rw [Set.indicator_of_notMem he,zero_mul]
    exact bill_nn _ _ _
  rw [integral_mul_const,integral_indicator_one (bad_meas R X)] at ub
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 512*(R.card:ℝ))
  linarith

lemma slope_eq {u : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) : Sieve.slope u = slope u := by
  unfold Sieve.slope slope
  rw [min_eq_left hu.2,max_eq_right hu.1.le,add_comm]

theorem directed_bound (hs : spaced R) (hX : 8 ≤ X)
    (hR : ∀ x ∈ R, X ≤ x ∧ x ≤ 2*X) (hz : good R X z)
    (B t F i j : ℕ) (e : ℝ) (N : ℝ → Finset ℝ) :
    let w := Sieve.marks B t e (Sieve.draw z) R N
    pairs (Torus.directed w t (eps B F) i j) (w.pool i) (w.pool j) ≤
      width B t (eps B F) i * (32256 * R.card) := by
  intro w
  have ha : w.a = mark z.1 := by
    funext x
    change rounded (Sieve.slope z.1*x) = _
    rw [slope_eq hz.1.1]
    rfl
  have hb : w.b = mark z.2 := by
    funext x
    change rounded (Sieve.slope z.2*x) = _
    rw [slope_eq hz.1.2]
    rfl
  have hd : 0 ≤ width B t (eps B F) i := by
    have := eps_pos B F
    unfold width
    positivity
  change pairs (kernel w.a w.b (width B t (eps B F) i)) _ _ ≤ _
  rw [ha,hb]
  exact (pool_bound hs hz.1.1 hX hR (w.inside i) (w.inside j) hd).trans
    (mul_le_mul_of_nonneg_left (by linarith [hz.2]) hd)

#print axioms bad_meas
#print axioms bad_prob
#print axioms directed_bound

open Sieve


theorem joint {Q R : Finset ℝ} {N : ℝ → Finset ℝ} {B t D : ℕ} {e h c : ℝ}
    (ins : Instance Q N D) (sub : R ⊆ Q) (hm : 10 ≤ R.card) (ht : 4 ≤ t)
    (hh : 0 < h)
    (mc : ∀ U ⊆ R, MeasurableSet {w | ¬ regular B t e (draw w) U})
    (conc : ∀ U ⊆ R, prob (fun w => ¬ regular B t e (draw w) U) ≤ c)
    (small : c + R.card*c/h + R.card*(64/((t^12:ℕ):ℝ))/h + 1/4 < 1) :
    ∃ z, Success B t e h (draw z) R N ∧
      ∀ F i j : ℕ,
        let w := marks B t e (draw z) R N
        pairs (Torus.directed w t (eps B F) i j) (w.pool i) (w.pool j) ≤
          width B t (eps B F) i * (32256 * R.card) := by
  obtain ⟨X,hX,hR⟩ := Sieve.band ins sub hm
  have hb : prob (fun w => ¬ good R X w) ≤ 1/4 := bad_prob hX hR (by omega)
  obtain ⟨z,hz,hg⟩ := Sieve.simultaneous (N := N) ins sub hm ht hh (good R X)
    (bad_meas R X) mc conc (lt_of_le_of_lt (add_le_add le_rfl hb) small)
  exact ⟨z,hz,fun F i j => directed_bound (fun x hx y hy => ins.dist x (sub hx) y (sub hy))
    hX hR hg B t F i j e N⟩

#print axioms joint
end
end GN53.Full.Parallel


end AuditParallelEvent

section AuditSievePlan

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

end AuditSievePlan

section AuditCombine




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

end AuditCombine

section AuditSieveScalar


namespace GN53.Full.Sieve
noncomputable section
open Finset Filter Ledger
set_option maxHeartbeats 3000000
variable {B : ℕ}

def Concentration (B : ℕ) : Prop :=
  ∀ᶠ t : ℕ in atTop, ∀ R : Finset ℝ, spaced R → (∀ x ∈ R, 8 ≤ x) →
    (B+1)^t ≤ R.card → ∀ U ⊆ R,
    prob (fun z => ¬ regular B t (R.card/(t:ℝ)^10) (draw z) U) ≤ 1/(t:ℝ)^12

theorem scalar (hb : 1 ≤ B) (hc : Concentration B) : ScalarSieve B := by
  intro F
  obtain ⟨K,hK,hweighted⟩ := weighted_sum hb F
  refine ⟨K,coeff B,hK,coeff_pos hb,?_⟩
  unfold Concentration at hc
  filter_upwards [hc,exp_room hb F,eventually_ge_atTop (64*B)] with t hs hl ht
  intro R hsp hY hm
  have ht' : 64 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  have hm' : (B+1)^t ≤ R.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hr : 10 ≤ R.card := by
    refine le_trans ?_ hm'
    calc
      10 ≤ 2^4 := by norm_num
      _ ≤ (B+1)^t := (Nat.pow_le_pow_left (by omega : 2 ≤ B+1) 4).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hp : 0 < R.card := by omega
  have hq : penalty t ≤ 1 := by
    unfold penalty
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by exact_mod_cast ht1)
  have hq' : 0 ≤ penalty t := by unfold penalty; positivity
  have ha : 1 ≤ Real.exp (coeff B * Real.sqrt t) := by
    have := coeff_pos hb
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hv := fun j (hj : j < t) (hL : splitAt t ≤ j) =>
    tail hb ht1 hm' (zero_le_one.trans ha) hl hj hL
  have hn := numeric_of_tail hb ht hp le_rfl ha hq hv
  obtain ⟨cut,ls⟩ := split_size t
  have small := cost hb ht' hm' hr ha cut ls hv (hweighted t R hm)
  refine ⟨splitAt t,R.card/(t:ℝ)^10,R.card/(t:ℝ)^10,penalty t,1/(t:ℝ)^12,
    ⟨hn,cut,hq',hr,hv,small⟩,by positivity,hs R hsp hY hm',?_⟩
  exact prob_budget (by omega) hp le_rfl

theorem reduction (hb : 1 ≤ B) (hc : Concentration B) (C : ℕ) : Reduction B C :=
  Ledger.main hb C (scalar hb hc)

#print axioms scalar
#print axioms reduction
end
end GN53.Full.Sieve

end AuditSieveScalar

section AuditFreqArc



namespace GN53.Full.Freq
noncomputable section
open Finset
open MeasureTheory Project Torus
open scoped Classical

def arcI (u v x : ℝ) := u < Int.fract x ∧ Int.fract x ≤ v
def hit (u v : ℝ) (a : ℤ) (c x : ℝ) := ind (arcI u v (c+x*a))

variable {a b : ℤ} {u v : ℝ}
lemma hit_meas (u v : ℝ) (a : ℤ) (c : ℝ) : Measurable (hit u v a c) := by
  unfold hit ind arcI
  apply Measurable.ite _ measurable_const measurable_const
  have hm : Measurable (fun x : ℝ => Int.fract (c+x*a)) := by fun_prop
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

lemma hit_bd (u v : ℝ) (a : ℤ) (c x : ℝ) : |hit u v a c x| ≤ 1 := by
  unfold hit ind; split <;> simp

lemma hit_mass (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) (ha : a ≠ 0) (c : ℝ) :
    (∫ x, hit u v a c x ∂unit) = v-u := by
  let f := fun l => ind (arcI u v (c+l))
  have hf : Test f := by
    refine ⟨?_,?_,?_⟩
    · simpa [hit,f] using (show Measurable (fun x => hit u v 1 c x) from hit_meas u v 1 c)
    · intro x; simpa [hit,f] using hit_bd u v 1 c x
    · intro x n; simp [f,arcI,← add_assoc]
  have hi : Integrable (fun z : ℝ × ℝ => f (lin a 0 z)) (unit.prod unit) :=
    integr (hf.meas.comp (by unfold lin; fun_prop : Measurable (lin a 0))) (fun _ => hf.bound _)
  have h := uniform hf (show (a,(0:ℤ)) ≠ (0,0) by simp [ha])
  unfold square at h
  rw [integral_prod _ hi] at h
  have hm : (∫ l, f l ∂unit) = v-u := by
    simpa only [f,arcI,add_comm c] using (show
      (∫ l, ind (u < Int.fract (l+c) ∧ Int.fract (l+c) ≤ v) ∂unit) = v-u from Cond.arc_mass hu huv hv c)
  rw [hm] at h
  simpa [lin,f,hit] using h

lemma shift_exists (ha : a ≠ 0) (b : ℤ) (δ : ℝ) :
    ∃ t w : ℝ, δ < w ∧ w ≤ δ + (a.natAbs.gcd b.natAbs : ℝ)/a.natAbs ∧
      (∃ m : ℤ, t*a = m) ∧ ∃ n : ℤ, t*b = w+n := by
  let R := (a.natAbs.gcd b.natAbs : ℝ)/a.natAbs
  have pa := Int.natAbs_pos.mpr ha
  have pg := Nat.gcd_pos_of_pos_left b.natAbs pa
  have hr : 0 < R := by unfold R; positivity
  let k := ⌊δ / R⌋ + 1
  have hk : δ < (k:ℝ)*R := by
    rw [← div_lt_iff₀ hr]
    simp [k]
  have hk' : (k:ℝ)*R ≤ δ+R := by
    have h := (le_div_iff₀ hr).mp (Int.floor_le (δ/R))
    unfold k; push_cast; linarith
  have hsg : ∃ z : ℤ, (a:ℝ) = (z:ℝ)*a.natAbs := by
    rcases Int.natAbs_eq a with e|e
    · exact ⟨1,by simpa using (congrArg (fun n : ℤ => (n:ℝ)) e)⟩
    · exact ⟨-1,by simpa using (congrArg (fun n : ℤ => (n:ℝ)) e)⟩
  obtain ⟨z,hz⟩ := hsg
  have hg : (a.natAbs.gcd b.natAbs:ℝ) = (a:ℝ)*a.gcdA b + (b:ℝ)*a.gcdB b := by
    exact_mod_cast Int.gcd_eq_gcd_ab a b
  refine ⟨(k:ℝ)*a.gcdB b/a.natAbs, k*R,hk,hk',⟨k*a.gcdB b*z,?_⟩, -(k*z*a.gcdA b),?_⟩
  · push_cast; rw [hz]; field_simp
  · unfold R; push_cast; rw [hg,hz]; field_simp; ring
lemma saw {x w : ℝ} (hu : 0 ≤ u) (hv : v < 1) (hw : v-u < w) (hw' : 0 ≤ w) :
    ind (arcI u v x) ≤ w + Int.fract (v-(x+w)) - Int.fract (v-x) := by
  have he : ∀ y : ℝ, Int.fract (y-w) ≥ Int.fract y - w := by
    intro y
    have ht : (⌊y-w⌋:ℝ) ≤ ⌊y⌋ := by exact_mod_cast Int.floor_mono (sub_le_self y hw')
    unfold Int.fract
    linarith
  rw [← sub_sub]
  unfold ind
  split
  · rename_i h
    have h' : Int.fract (v-x) < w := by
      have hh : Int.fract (v-x) = v - Int.fract x := by
        have h1 := h.1
        have h2 := h.2
        rw [show v-x = (v-Int.fract x) - (⌊x⌋:ℝ) by unfold Int.fract; ring,
          Int.fract_sub_intCast,Int.fract_eq_self.mpr ⟨by linarith,by linarith⟩]
      rw [hh]; linarith [h.1]
    have ht : ⌊v-x-w⌋ < ⌊v-x⌋ := by
      apply Int.floor_lt.mpr
      unfold Int.fract at h'; linarith
    have ht' : (⌊v-x-w⌋:ℝ) + 1 ≤ ⌊v-x⌋ := by exact_mod_cast ht
    unfold Int.fract; linarith
  · linarith [he (v-x)]


def auxF (u v : ℝ) (a b : ℤ) (c d x : ℝ) :=
  hit u v a c x * Int.fract (v-(d+x*b))

lemma joint (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) (ha : a ≠ 0) (b : ℤ) (c d : ℝ) :
    (∫ x, hit u v a c x * hit u v b d x ∂unit) ≤
      (v-u + (a.natAbs.gcd b.natAbs:ℝ)/a.natAbs) * (v-u) := by
  obtain ⟨t,w,hw,hw',⟨m,hm⟩,n,hn⟩ := shift_exists ha b (v-u)
  let F := auxF u v a b c d
  have hper : Function.Periodic F 1 := by
    intro x
    simp only [F,auxF,hit,arcI,add_mul,one_mul,← add_assoc,Int.fract_add_intCast,
      ← sub_sub,Int.fract_sub_intCast]
  have hfm : Measurable F :=
    (hit_meas u v a c).mul (by fun_prop : Measurable fun x : ℝ => Int.fract (v-(d+x*b)))
  have hfb (x) : |F x| ≤ 1 := by
    unfold F auxF
    rw [abs_mul,abs_of_nonneg (Int.fract_nonneg (v-(d+x*b)))]
    exact (mul_le_mul (hit_bd u v a c x) (Int.fract_lt_one _).le (Int.fract_nonneg _) zero_le_one).trans (by norm_num)
  have h1 : Integrable F unit := integr hfm hfb
  have h2 : Integrable (fun x => F (x+t)) unit :=
    integr (hfm.comp (by fun_prop : Measurable fun x : ℝ => x+t)) (fun _ => hfb _)
  have h3 : Integrable (hit u v a c) unit := integr (hit_meas ..) (hit_bd u v a c)
  have h4 : Integrable (fun x => hit u v a c x * hit u v b d x) unit := by
    refine integr ((hit_meas ..).mul (hit_meas ..)) fun x => ?_
    rw [abs_mul]
    exact (mul_le_mul (hit_bd u v a c x) (hit_bd u v b d x) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have he (x) : hit u v a c (x+t) = hit u v a c x := by
    simp only [hit,arcI,add_mul,hm,← add_assoc,Int.fract_add_intCast]
  have hb (x) : F (x+t) = hit u v a c x * Int.fract (v-(d+x*b+w)) := by
    unfold F auxF
    rw [he,add_mul,hn,← add_assoc,← add_assoc,← sub_sub,Int.fract_sub_intCast]
  have hle (x) : hit u v a c x * hit u v b d x ≤ w * hit u v a c x + F (x+t) - F x := by
    rw [hb]
    have hpos : 0 ≤ hit u v a c x := by unfold hit ind; split <;> norm_num
    have h := mul_le_mul_of_nonneg_left (saw (x := d+x*b) hu hv hw (by linarith)) hpos
    unfold hit at h
    unfold F auxF hit
    linarith only [h]
  have h5 : Integrable (fun x => w * hit u v a c x + F (x+t)) unit := (h3.const_mul w).add h2
  have h6 : Integrable (fun x => w * hit u v a c x + F (x+t) - F x) unit := h5.sub h1
  refine (integral_mono h4 h6 hle).trans ?_
  rw [integral_sub h5 h1,integral_add (h3.const_mul w) h2,
    integral_const_mul,hit_mass hu huv hv ha, translate F hper, add_sub_cancel_right]
  exact mul_le_mul_of_nonneg_right hw' (sub_nonneg.mpr huv)


theorem arc_pair (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < 1) :
    Pair unit (arcI u v) (v-u) := by
  intro a b ha hb c d
  let A := hit u v a c
  let B := hit u v b d
  let δ := v-u
  have hA : Integrable A unit := integr (hit_meas ..) (hit_bd u v a c)
  have hB : Integrable B unit := integr (hit_meas ..) (hit_bd u v b d)
  have hAB : Integrable (fun x => A x * B x) unit := by
    refine integr ((hit_meas ..).mul (hit_meas ..)) fun x => ?_
    rw [abs_mul]
    exact (mul_le_mul (hit_bd u v a c x) (hit_bd u v b d x) (abs_nonneg _) zero_le_one).trans (by norm_num)
  have ub : (∫ x, A x * B x ∂unit) ≤ (δ + kernel a.natAbs b.natAbs) * δ := by
    unfold kernel
    rcases le_total (a.natAbs:ℝ) (b.natAbs:ℝ) with h|h
    · rw [max_eq_right h,Nat.gcd_comm]
      simp_rw [mul_comm (A _) (B _)]
      exact joint hu huv hv hb a d c
    · rw [max_eq_left h]
      exact joint hu huv hv ha b c d
  have e : (fun x => term (arcI u v) δ a c x * term (arcI u v) δ b d x) =
      (fun x => A x*B x - δ*B x - A x*δ + δ*δ) := by
    funext x
    change (A x - δ)*(B x - δ) = _
    ring
  rw [e]
  have h1 : Integrable (fun x => A x*B x - δ*B x) unit := hAB.sub (hB.const_mul δ)
  have h2 : Integrable (fun x => A x*B x - δ*B x - A x*δ) unit := h1.sub (hA.mul_const δ)
  refine ⟨h2.add (integrable_const _),?_⟩
  rw [integral_add h2 (integrable_const _), integral_sub h1 (hA.mul_const δ),
    integral_sub hAB (hB.const_mul δ), integral_const_mul, integral_mul_const,
    show (∫ x, A x ∂unit) = δ from hit_mass hu huv hv ha c,
    show (∫ x, B x ∂unit) = δ from hit_mass hu huv hv hb d,
    integral_const,probReal_univ,one_smul]
  change _ ≤ δ * _
  linarith only [ub]

#print axioms arc_pair

end
end GN53.Full.Freq

end AuditFreqArc

section AuditClamp



namespace GN53.Full.Clamp
noncomputable section
open Finset Sieve Project
open scoped Classical
set_option maxHeartbeats 2200000

def n (x : ℝ) := ⌊x/8⌋
def offset (x a : ℝ) := x/8+1/2 + a*Int.fract (x/8)
def test (r x u : ℝ) := |(rounded (slope u*x):ℝ) - slope u*x| ≤ r
def window (r w : ℝ) := Freq.arcI (1/2-r) (1/2+r) w
def proxy (x a u : ℝ) := offset x a + u * n x

lemma mult {Y : Finset ℝ} (hs : spaced Y) (k : ℤ) :
    (Y.filter fun y => n y = k).card ≤ 8 := by
  let T := Y.filter fun y => n y = k
  have hx (x : ℝ) (h : x ∈ T) : 0 ≤ x-8*k ∧ x-8*k < 8 := by
    have h' := Int.floor_eq_iff.mp (show ⌊x/8⌋ = k from (mem_filter.mp h).2)
    constructor <;> linarith [h'.1,h'.2]
  refine le_trans (b:=(range 8).card) ?_ (by simp)
  apply card_le_card_of_injOn (fun x : ℝ => ⌊x-8*k⌋₊)
  · intro x h
    exact mem_range.mpr ((Nat.floor_lt (hx x h).1).mpr (by norm_num; exact (hx x h).2))
  intro x h y i eq
  change ⌊x-8*k⌋₊ = ⌊y-8*k⌋₊ at eq
  have h1 := Nat.floor_le (hx x h).1
  have h2 := Nat.lt_floor_add_one (x-8*k)
  rw [eq] at h1 h2
  by_contra ne
  apply (hs x (mem_filter.mp h).1 y (mem_filter.mp i).1 ne).not_gt
  exact abs_lt.mpr ⟨by linarith [Nat.lt_floor_add_one (y-8*k)],by linarith [Nat.floor_le (hx y i).1]⟩

lemma repr_test (r x u : ℝ) :
    test r x u ↔ |Int.fract (slope u*x+1/2)-1/2| ≤ r := by
  rw [test,rounded,Int.fract,← abs_neg ((slope u*x+1/2) - _ - _)]
  ring_nf

lemma close {a u ε : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) (ha : |u-a| < ε) (x : ℝ) :
    |(slope u*x+1/2) - proxy x a u| < ε := by
  rw [show slope u*x+1/2 - proxy x a u = (u-a)*Int.fract (x/8) by
    unfold proxy offset n Sieve.slope Int.fract
    rw [min_eq_left hu.2,max_eq_right hu.1.le]
    ring,abs_mul,abs_of_nonneg (Int.fract_nonneg (x/8))]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le).trans_lt ha

lemma transfer {x y r ε : ℝ} (h : |Int.fract x - 1/2| ≤ r)
    (he : |x-y| < ε) (hr : r+ε < 1/2) :
    |Int.fract y - 1/2| < r+ε := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  obtain ⟨e1,e2⟩ := abs_lt.mp he
  unfold Int.fract at h1 h2 ⊢
  have eq : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [eq]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

lemma sandwich {a u ε r : ℝ} (hu : u ∈ Set.Ioc (0:ℝ) 1) (ha : |u-a| < ε)
    (hr : r+ε < 1/2) (x : ℝ) :
    (window (r-ε) (proxy x a u) → test r x u) ∧ (test r x u → window (r+ε) (proxy x a u)) := by
  have h := close hu ha x
  rw [repr_test]
  unfold window Freq.arcI
  constructor
  · rintro ⟨l,b⟩
    rw [abs_sub_comm] at h
    have hh := transfer (r:=r-ε) (x:=proxy x a u) (abs_le.mpr ⟨by linarith,by linarith⟩)
      h (by linarith [abs_nonneg (proxy x a u - (slope u*x+1/2))])
    linarith
  intro ht
  obtain ⟨hl,hu'⟩ := abs_lt.mp (transfer ht h hr)
  constructor <;> linarith

#print axioms sandwich
#print axioms mult
end
end GN53.Full.Clamp

end AuditClamp

section AuditSlice

namespace GN53.Full.Clamp
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
set_option maxHeartbeats 2000000
variable {Y : Finset ℝ} {M m : ℕ} {A r lam c : ℝ}

def Z (Y : Finset ℝ) (a r u : ℝ) :=
  Cond.centered Y n (fun x => offset x a) (window r) (2*r) u

lemma card_eq (hY : ∀ x ∈ Y, 8 ≤ x) (a r u : ℝ) :
    Z Y a r u = ((Y.filter fun x => window r (proxy x a u)).card:ℝ) - Y.card*(2*r) := by
  have hh : Y.filter (fun x => n x ≠ 0) = Y := by
    apply filter_eq_self.mpr
    intro x hx
    have : (1:ℤ) ≤ ⌊x/8⌋ := Int.le_floor.mpr (by norm_num;linarith [hY x hx])
    unfold n
    omega
  unfold Z Cond.centered
  rw [hh,sum_sub_distrib,sum_const,nsmul_eq_mul]
  congr 1
  have hs := sum_filter (s:=Y) (p:=fun x => window r (proxy x a u)) (f:=fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hs
  rw [hs]
  apply sum_congr rfl
  intro x _
  change ind (window r (proxy x a u)) = _
  unfold ind
  split_ifs <;> rfl

lemma Zmeas (Y : Finset ℝ) (a r : ℝ) : Measurable (Z Y a r) := by
  unfold Z Cond.centered
  apply Finset.measurable_fun_sum
  intro x _
  exact (Freq.hit_meas (1/2-r) (1/2+r) (n x) (offset x a)).sub measurable_const

lemma slice (hm : 0 < M) (hA : 0 ≤ A) (hb : Freq.Bound M A)
    (hd : 0 ≤ r) (hr : r < 1/2) (hs : spaced Y) (hy : Y.card ≤ m)
    (hl : 0 < lam) (hv : Freq.covBudget m M 8 1 A ≤ c*lam^2) (a : ℝ) :
    Torus.unit.real {u | lam < |Z Y a r u|} ≤ c := by
  have hp : Freq.Pair Torus.unit (window r) (2*r) := by
    have h := Freq.arc_pair (u:=1/2-r) (v:=1/2+r) (by linarith) (by linarith) (by linarith)
    rw [show (1:ℝ)/2+r-(1/2-r)=2*r by ring] at h
    exact h
  obtain ⟨hi,hu⟩ := Freq.moment hb hA (by positivity) hm hp m 8 Y n
    (fun x => offset x a) hy (mult hs)
  have hv' : (∫ u, |Z Y a r u|^2 ∂Torus.unit) ≤ c*lam^2 := by
    simp only [sq_abs]
    refine hu.trans (le_trans ?_ hv)
    unfold Freq.covBudget
    push_cast
    gcongr
    linarith
  have hme := measurableSet_lt (measurable_const (a:=lam)) (Zmeas Y a r).abs
  rw [← integral_indicator_one hme]
  have he : ({u | lam < |Z Y a r u|} : Set ℝ).indicator (1 : ℝ → ℝ) =
      fun u => ind (lam < |Z Y a r u|) := by
    funext u
    simp [Set.indicator,ind]
  rw [he]
  exact Cond.cheb (Z:=fun u => |Z Y a r u|) hl (by simp only [sq_abs];exact hi)
    hv' (fun _ h => h.le)
#print axioms slice
end
end GN53.Full.Clamp

end AuditSlice

section AuditStrip

namespace GN53.Full.Clamp
noncomputable section
open Finset Project MeasureTheory
open scoped Classical
set_option maxHeartbeats 2400000
variable {Y : Finset ℝ} {M m T : ℕ} {A r lam c : ℝ}

def pass (Y : Finset ℝ) (r u : ℝ) := Y.filter fun x => test r x u
def fail (Y : Finset ℝ) (r e u : ℝ) :=
  e < |((pass Y r u).card:ℝ) - Y.card*(2*r)|

lemma meas (Y : Finset ℝ) (r e : ℝ) : MeasurableSet {u | fail Y r e u} := by
  have h (x : ℝ) : MeasurableSet {u | test r x u} := by
    unfold test Sieve.slope rounded
    apply measurableSet_le <;> fun_prop
  have eq : (fun u => ((pass Y r u).card:ℝ)) = fun u => ∑ x ∈ Y, ind (test r x u) := by
    funext u
    have hs := sum_filter (s:=Y) (p:=fun x => test r x u) (f:=fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at hs
    exact hs.trans (sum_congr rfl fun x _ => by unfold ind;split_ifs <;> rfl)
  have hm : Measurable (fun u => ((pass Y r u).card:ℝ)) := by
    rw [eq]
    exact Finset.measurable_fun_sum _ fun x _ =>
      Measurable.ite (h x) measurable_const measurable_const
  exact measurableSet_lt measurable_const (hm.sub measurable_const).abs

theorem one (hm : 0 < M) (hA : 0 ≤ A) (hb : Freq.Bound M A)
    (ht : 0 < T) (hd : 1/(T:ℝ) ≤ r) (hr : r+1/(T:ℝ) < 1/2)
    (hs : spaced Y) (hy : Y.card ≤ m) (hY : ∀ x ∈ Y, 8 ≤ x)
    (hl : 0 < lam) (hv : Freq.covBudget m M 8 1 A ≤ c*lam^2) :
    Torus.unit.real {u | fail Y r (lam + 2*m*(1/(T:ℝ))) u} ≤
      ((T:ℝ)+1)*(c+c) := by
  let ε := 1/(T:ℝ)
  let U := {u | fail Y r (lam + 2*m*ε) u}
  let E := fun (k : ℕ) (v : ℝ) => {u | lam < |Z Y ((k:ℝ)/T) v u|}
  let W := fun k => E k (r-ε) ∪ E k (r+ε)
  have he : 0 < ε := by unfold ε; positivity
  have dom : U ∩ Set.Ioc (0:ℝ) 1 ⊆ ⋃ k ∈ range (T+1), W k := by
    intro u hu
    obtain ⟨bad,t⟩ := hu
    let k := ⌊u*T⌋₊
    have hp : 0 < (T:ℝ) := by positivity
    have hk : (k:ℝ) ≤ u*T := Nat.floor_le (mul_nonneg t.1.le hp.le)
    have hk' : k ≤ T := by exact_mod_cast hk.trans (mul_le_of_le_one_left hp.le t.2)
    have ha : |u - (k:ℝ)/T| < ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr hk))]
      unfold ε
      rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ hp,add_comm]
      exact Nat.lt_floor_add_one _
    refine Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (by omega),?_⟩
    by_contra hw
    obtain ⟨h1,h2⟩ := not_or.mp hw
    have hl' := (abs_le.mp (not_lt.mp (show ¬ lam < |Z Y ((k:ℝ)/T) (r-ε) u| from h1))).1
    have hr' := (abs_le.mp (not_lt.mp (show ¬ lam < |Z Y ((k:ℝ)/T) (r+ε) u| from h2))).2
    rw [card_eq hY] at hl' hr'
    have low : (Y.filter fun x => window (r-ε) (proxy x ((k:ℝ)/T) u)) ⊆ pass Y r u := by
        intro x hx
        exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(sandwich t ha hr x).1 (mem_filter.mp hx).2⟩
    have high : pass Y r u ⊆ Y.filter fun x => window (r+ε) (proxy x ((k:ℝ)/T) u) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(sandwich t ha hr x).2 (mem_filter.mp hx).2⟩
    have aux := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hy) he.le
    change lam+2*m*ε < |((pass Y r u).card:ℝ)-Y.card*(2*r)| at bad
    apply bad.not_ge
    apply abs_le.mpr
    constructor
    · linarith only [hl',aux,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card low)]
    · linarith only [hr',aux,Nat.cast_le (α:=ℝ) |>.mpr (card_le_card high)]
  have eq : Torus.unit.real U = Torus.unit.real (U ∩ Set.Ioc (0:ℝ) 1) := by
    apply measureReal_congr
    filter_upwards [show ∀ᵐ x ∂Torus.unit, x ∈ Set.Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with x hx
    simp [hx]
  rw [eq]
  refine (measureReal_mono (μ:=Torus.unit) dom (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ W).trans ?_)
  have h' : r+ε < 1/2 := hr
  have h'' : ε ≤ r := hd
  refine (sum_le_sum (g:=fun _ => c+c) fun k _ => (measureReal_union_le _ _).trans
    (add_le_add (slice hm hA hb (by linarith : 0 ≤ r-ε) (by linarith) hs hy hl hv _)
       (slice hm hA hb (by linarith : 0 ≤ r+ε) h' hs hy hl hv _))).trans_eq ?_
  simp [mul_add]
#print axioms one
end
end GN53.Full.Clamp

end AuditStrip

section AuditPlane


namespace GN53.Full.Clamp
noncomputable section
open Finset Project MeasureTheory Sieve
open scoped Classical
set_option maxHeartbeats 2500000

lemma both (Y : Finset ℝ) (u v : ℝ) (B i : ℕ) :
    raw B (draw (u,v)) Y i = pass (pass Y (radius B i) u) (radius B i) v := by
  ext x
  simp only [raw, pass, mem_filter, and_assoc]
  rfl

lemma twice {Y : Finset ℝ} {u v e : ℝ} {B i : ℕ}
    (h : 2*radius B i ≤ 1) (hr : 0 ≤ radius B i)
    (a : ¬ fail Y (radius B i) e u)
    (b : ¬ fail (pass Y (radius B i) u) (radius B i) e v) :
    |((raw B (draw (u,v)) Y i).card:ℝ) - Sieve.density B i * Y.card| ≤ 2*e := by
  have h' := not_lt.mp a
  have h'' := not_lt.mp b
  have m := mul_le_mul_of_nonneg_right h' (by positivity : 0 ≤ 2*radius B i)
  have hl := mul_le_of_le_one_right ((abs_nonneg _).trans h') h
  have h3 := m.trans hl
  rw [← abs_of_nonneg (by positivity : 0 ≤ 2*radius B i), ← abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*radius B i)] at h3
  rw [both]
  unfold Sieve.density
  obtain ⟨l,r⟩ := abs_le.mp h''
  obtain ⟨l',r'⟩ := abs_le.mp h3
  exact abs_le.mpr ⟨by linarith only [l,l'],by linarith only [r,r']⟩

lemma slice_total {Y : Finset ℝ} {B t : ℕ} {e p : ℝ}
    (small : ∀ i < t, 0 ≤ radius B i ∧ 2*radius B i ≤ 1)
    (single : ∀ U ⊆ Y, ∀ i < t, Torus.unit.real {u | fail U (radius B i) e u} ≤ p) :
    prob (fun z => ¬ regular B t (2*e) (draw z) Y) ≤ (t:ℝ)*p + t*p := by
  let A := {z | ¬ regular B t (2*e) (draw z) Y}
  let U := fun i => {u | fail Y (radius B i) e u}
  let W := ⋃ i ∈ range t, U i
  have mc : MeasurableSet W := MeasurableSet.biUnion (range t).countable_toSet (fun i _ => meas _ _ _)
  have hm : MeasurableSet A := measurable_failure _ _ _ _
  have hW : Torus.unit.real W ≤ t*p := by
    refine (measureReal_biUnion_finset_le _ U).trans ?_
    simpa using sum_le_sum (s:=range t) (g:=fun _ => p)
      (f:=fun i => Torus.unit.real (U i)) (fun i hi => single Y (Subset.refl Y) i (mem_range.mp hi))
  let f := A.indicator (1 : ℝ × ℝ → ℝ)
  let g := W.indicator (1 : ℝ → ℝ)
  have hi : Integrable f (Torus.unit.prod Torus.unit) := (integrable_const _).indicator hm
  have hg : Integrable g Torus.unit := (integrable_const _).indicator mc
  have hdom (u : ℝ) : (∫ v, f (u,v) ∂Torus.unit) ≤ g u + t*p := by
    have hh : MeasurableSet {v | (u,v) ∈ A} :=
      hm.preimage (show Measurable (fun v => (u,v)) by fun_prop)
    have eq : (∫ v, f (u,v) ∂Torus.unit) = Torus.unit.real {v | (u,v) ∈ A} := by
      rw [← integral_indicator_one hh]
      simp [f,Set.indicator]
    rw [eq]
    by_cases hu : u ∈ W
    · rw [show g u = 1 by simp [g,hu]]
      have : 0 ≤ (t:ℝ)*p := measureReal_nonneg.trans hW
      simpa using (measureReal_mono (μ:=Torus.unit)
        (Set.subset_univ {v | (u,v) ∈ A})).trans (le_add_of_nonneg_right this)
    rw [show g u = 0 by simp [g,hu],zero_add]
    let E := fun i => {v | fail (pass Y (radius B i) u) (radius B i) e v}
    have sub : {v | (u,v) ∈ A} ⊆ ⋃ i ∈ range t, E i := by
      intro v hv
      by_contra h
      apply hv
      intro i hi'
      exact twice (small i hi').2 (small i hi').1
        (fun bad => hu (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi',bad⟩))
        (fun bad => h (Set.mem_iUnion₂.mpr ⟨i,mem_range.mpr hi',bad⟩))
    refine (measureReal_mono (μ:=Torus.unit) sub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ E).trans ?_)
    simpa using sum_le_sum (s:=range t) (g:=fun _ => p)
      (f:=fun i => Torus.unit.real (E i)) (fun i hi =>
        single _ (filter_subset _ _) i (mem_range.mp hi))
  change Torus.square.real A ≤ _
  rw [← integral_indicator_one hm]
  unfold Torus.square
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (hg.add (integrable_const _)) hdom).trans ?_
  change (∫ u, g u + t*p ∂Torus.unit) ≤ _
  rw [integral_add hg (integrable_const _),integral_const,probReal_univ,one_smul]
  unfold g
  rw [integral_indicator_one mc]
  exact add_le_add hW le_rfl
theorem concentration {B t M T : ℕ} {R : Finset ℝ} {A lam c e : ℝ}
    (hm : 0 < M) (hA : 0 ≤ A) (hb : Freq.Bound M A)
    (ht : 0 < T) (hd : ∀ i < t, 1/(T:ℝ) ≤ radius B i)
    (hr : ∀ i < t, radius B i+1/(T:ℝ) < 1/2)
    (hs : spaced R) (hY : ∀ x ∈ R, 8 ≤ x)
    (hl : 0 < lam) (hv : Freq.covBudget R.card M 8 1 A ≤ c*lam^2)
    (he : 2*(lam+2*R.card*(1/(T:ℝ))) ≤ e) (U : Finset ℝ) (hU : U ⊆ R) :
    prob (fun z => ¬ regular B t e (draw z) U) ≤
      t*(((T:ℝ)+1)*(c+c)) + t*(((T:ℝ)+1)*(c+c)) := by
  have hm' : ∀ z, regular B t (2*(lam+2*R.card*(1/(T:ℝ)))) (draw z) U →
      regular B t e (draw z) U := fun _ h i hi => (h i hi).trans he
  refine (measureReal_mono (μ:=Torus.square)
    (show {z | ¬ regular B t e (draw z) U} ⊆
      {z | ¬ regular B t (2*(lam+2*R.card*(1/(T:ℝ)))) (draw z) U}
      from fun z => mt (hm' z)) (measure_ne_top _ _)).trans ?_
  apply slice_total
  · intro i hi
    have h : (0:ℝ) < 1/T := by positivity
    constructor <;> linarith [hd i hi,hr i hi]
  intro V hV i hi
  have sub := hV.trans hU
  exact one hm hA hb ht (hd i hi) (hr i hi) (fun x hx y hy => hs x (sub hx) y (sub hy))
    (card_le_card sub) (fun x hx => hY x (sub hx)) hl hv
#print axioms concentration
#print axioms slice_total
end
end GN53.Full.Clamp

end AuditPlane

section AuditQuant



namespace GN53.Full.Clamp
noncomputable section
open Finset Sieve Filter
set_option maxHeartbeats 4000000
variable {R : Finset ℝ} {B t M : ℕ} {A : ℝ}

lemma support (hb : 1 ≤ B) (ht : 64*B ≤ t) {i : ℕ} (hi : i < t) :
    1/((t^11:ℕ):ℝ) ≤ radius B i ∧ radius B i + 1/((t^11:ℕ):ℝ) < 1/2 := by
  have hp : (1:ℝ) ≤ B := by exact_mod_cast hb
  have hh : (64:ℝ)*B ≤ t := by exact_mod_cast ht
  have hh' : (i:ℝ)+1 ≤ t := by exact_mod_cast hi
  have ht' : (1:ℝ) ≤ t := by linarith
  have h1 : 8 ≤ 4*(B:ℝ)*(i+1:ℝ)*(i+2:ℝ) := by
    calc
      _ = 4*(1:ℝ)*1*2 := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  have h2 : 4*(B:ℝ)*(i+1:ℝ)*(i+2:ℝ) ≤ (t:ℝ)^11 := by
    calc
      _ ≤ ((t:ℝ)/2)*t*(2*t) := by gcongr <;> linarith
      _ = (t:ℝ)^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht' (by decide)
  unfold radius
  push_cast
  have h3 := one_div_le_one_div_of_le (by linarith) h1
  have h4 := one_div_le_one_div_of_le (by linarith) h2
  exact ⟨h4,by linarith⟩

lemma variance {m : ℕ} (ht : 0 < t) (hm : M ≤ m) (hp : 0 < M) (ha : 0 ≤ A)
    (h : 2176*(t:ℝ)^44*A ≤ M) :
    Freq.covBudget m M 8 1 A ≤ (1/(8*(t:ℝ)^24)) * (m/(4*(t:ℝ)^10))^2 := by
  have h' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hp' : 0 < (M:ℝ) := by exact_mod_cast hp
  unfold Freq.covBudget
  have e : (m:ℝ)/M + 2*8 ≤ 17*m/M := by field_simp;linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right e zero_le_one) (by positivity)) ha).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (m:ℝ))]

theorem regular_bound (hb : 1 ≤ B) (ht : 64*B ≤ t) (hs : spaced R) (hY : ∀ x ∈ R, 8 ≤ x)
    (hm : M ≤ R.card) (hp : 0 < M) (ha : 0 ≤ A) (bound : Freq.Bound M A)
    (h : 2176*(t:ℝ)^44*A ≤ M) (U : Finset ℝ) (sub : U ⊆ R) :
    prob (fun z => ¬ regular B t (R.card/(t:ℝ)^10) (draw z) U) ≤ 1/(t:ℝ)^12 := by
  have ht' : (8:ℝ) ≤ t := by exact_mod_cast (show 8 ≤ t by omega)
  have htp : 0 < t := by omega
  have him := hp.trans_le hm
  refine (concentration hp ha bound (pow_pos htp 11)
    (fun i hi => (support hb ht hi).1) (fun i hi => (support hb ht hi).2)
    hs hY (by positivity) (variance htp hm hp ha h) ?_ U sub).trans ?_
  · push_cast
    field_simp
    nlinarith [show (1:ℝ) ≤ t^11 by exact one_le_pow₀ (by linarith)]
  · push_cast
    field_simp
    nlinarith [show (1:ℝ) ≤ t^11 by exact one_le_pow₀ (by linarith)]

lemma reserves (hb : 1 ≤ B) (F : ℕ) :
    ∀ᶠ t : ℕ in atTop, 2176*(t:ℝ)^44*Real.exp (coeff B * Real.sqrt t) ≤
      (((B+1)^t:ℕ):ℝ) := by
  have hr := radix_gt hb
  have hn : ‖(radix B)⁻¹‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ hr
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 44 hn).tendsto_atTop_zero
  have he := hs.eventually (gt_mem_nhds (show (0:ℝ) < 1/2176 by norm_num))
  filter_upwards [he,exp_room hb F,eventually_ge_atTop 1] with t h h' ht
  have h1 : 2176*(t:ℝ)^44 ≤ radix B ^ t := by
    change (t:ℝ)^44 * ((radix B)⁻¹)^t < 1/2176 at h
    rw [inv_pow,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) (by norm_num)] at h
    linarith
  have hh : 1 ≤ price B F := by
    unfold price
    rw [le_div_iff₀ (eps_pos B F)]
    linarith [eps_small B F,one_le_pow₀ (show (1:ℝ) ≤ B by exact_mod_cast hb) (n:=5)]
  have h2 := h'.trans (pow_le_pow_right₀ hr.le (split_size t).1)
  have h3 := (le_mul_of_one_le_left (Real.exp_pos _).le
      (one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ (show (1:ℝ) ≤ t by exact_mod_cast ht) (n:=36)))).trans h2
  refine (mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [← mul_pow,← sq]
  unfold radix
  rw [Real.sq_sqrt (by positivity)]
  push_cast
  rfl

#print axioms reserves
#print axioms regular_bound
end
end GN53.Full.Clamp

end AuditQuant

section AuditSieveFinal



namespace GN53.Full.Sieve
noncomputable section
open Filter
variable {B : ℕ}

/-- Feed the uniform fixed-subset estimate into the numerical sieve. -/
theorem concentration (hb : 1 ≤ B) : Concentration B := by
  have hb' : 1 < B+1 := by omega
  unfold Concentration
  filter_upwards [Clamp.reserves hb 0,Peel.eventual_bound hb' (coeff_pos hb),
    eventually_ge_atTop (64*B)] with t hr hf ht
  intro R hs hy hm
  exact Clamp.regular_bound hb ht hs hy hm (by positivity) (Real.exp_pos _).le hf hr

theorem scalar_closed (hb : 1 ≤ B) : Ledger.ScalarSieve B :=
  scalar hb (concentration hb)

theorem supply_closed (hb : 1 ≤ B) : Supply B :=
  Ledger.supply hb (scalar_closed hb)

theorem reduction_closed (hb : 1 ≤ B) (C : ℕ) : Reduction B C :=
  reduction hb (concentration hb) C

#print axioms concentration
#print axioms scalar_closed
#print axioms supply_closed
#print axioms reduction_closed
end
end GN53.Full.Sieve

end AuditSieveFinal

section AuditFullChain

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

end AuditFullChain

section AuditLinear

namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1700000

theorem linear {B : ℕ} (hb : 1 ≤ B) :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*(B+1)^d ≤ Q.card → Room d D Q.card → Goal Q N B d := by
  obtain ⟨K,t₀,hK,h⟩ := fullExpansion hb 0
  refine ⟨K,t₀,hK,?_⟩
  intro Q N D d ins hd hm hr
  have hem : Sep B ∅ := by simp [Sep]
  obtain ⟨s,hs,_,hc,hf,hp⟩ := h Q N D ins ∅ (empty_subset _) (by simp)
    (by simp [Free]) hem d hd (by simpa [cover] using hm) (by simpa [cover] using hr)
  exact ⟨s,hs,by simpa using hc,hf,hp⟩

def RingSep (B : ℕ) (s : Finset ℝ) (L : ℝ) : Prop :=
  ∀ c : ℝ → ℤ, (∀ x ∈ s, |c x| ≤ (B:ℤ)) → (∃ x ∈ s, c x ≠ 0) →
    ∀ r : ℝ, L ≤ r → ∀ z : ℤ, 1 ≤ |(∑ x ∈ s, (c x:ℝ)*x) + z*r|

lemma uniform_moduli {B : ℕ} {s : Finset ℝ} {X : ℝ}
    (hx : 0 ≤ X) (band : ∀ x ∈ s, X ≤ x ∧ x ≤ 2*X) (h : Sep B s) :
    RingSep B s (2*B*s.card*X+1) := by
  intro c hc hn r hr z
  by_cases hz : z = 0
  · simpa [hz] using h c hc hn
  have hza : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |z| by have ht := abs_pos.mpr hz; omega)
  have hu : |∑ x ∈ s, (c x:ℝ)*x| ≤ 2*B*s.card*X := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _x ∈ s, (B:ℝ)*(2*X) := by
        apply sum_le_sum
        intro x hxs
        rw [abs_mul,abs_of_nonneg (hx.trans (band x hxs).1)]
        exact mul_le_mul (by exact_mod_cast hc x hxs) (band x hxs).2
          (hx.trans (band x hxs).1) (by positivity)
      _ = _ := by rw [sum_const,nsmul_eq_mul];ring
  have hr' : 0 ≤ r := le_trans (by positivity) hr
  have hl : r ≤ |(z:ℝ)*r| := by
    rw [abs_mul,abs_of_nonneg hr']
    exact le_mul_of_one_le_left hr' hza
  let S := ∑ x ∈ s, (c x:ℝ)*x
  have hs : |(z:ℝ)*r| ≤ |S+(z:ℝ)*r| + |S| := by
    simpa only [add_sub_cancel_left] using abs_sub (S+z*r) S
  change 1 ≤ |S+(z:ℝ)*r|
  change |S| ≤ _ at hu
  linarith

theorem linear_ring {B : ℕ} (hb : 1 ≤ B) :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*(B+1)^d ≤ Q.card → Room d D Q.card →
    ∃ s ⊆ Q, s.card = d ∧ Free N s ∧
      ∀ X : ℝ, 0 ≤ X → (∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) → RingSep B s (2*B*d*X+1) := by
  obtain ⟨K,d₀,hK,h⟩ := linear hb
  refine ⟨K,d₀,hK,?_⟩
  intro Q N D d ins hd hm hr
  obtain ⟨s,hs,hc,hf,hp⟩ := h Q N D d ins hd hm hr
  refine ⟨s,hs,hc,hf,?_⟩
  intro X hx band
  rw [← hc]
  exact uniform_moduli hx (fun x hh => band x (hs hh)) hp
#print axioms linear
#print axioms linear_ring
end
end GN53.Full



end AuditLinear

section AuditFreePick

open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1700000
variable {Q : Finset ℝ} {N : ℝ → Finset ℝ} {D : ℕ}

lemma push_free (ins : Instance Q N D) {S : Finset ℝ} {x : ℝ}
    (hx : x ∈ Q) (hs : S ⊆ Q) (skip : ∀ y ∈ S, y ∉ N x) (f : Free N S) :
    Free N (insert x S) := by
  intro a ha b hb e
  rcases mem_insert.mp ha with rfl|haS <;> rcases mem_insert.mp hb with rfl|hb
  · rfl
  · exact (skip b hb e).elim
  · exact (skip a haS (ins.sym _ hx _ (hs haS) e)).elim
  · exact f a haS b hb e

lemma greedy_free (ins : Instance Q N D) (d : ℕ) (S : Finset ℝ)
    (hs : S ⊆ Q) (hm : d = 0 ∨ (d-1)*(D+1) < S.card) :
    ∃ T ⊆ S, T.card = d ∧ Free N T := by
  induction d generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Free]⟩
  | succ d ih =>
    have hw : d*(D+1) < S.card := by simpa using hm
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt hw)
    have hq := hs hx
    obtain ⟨T,ht,hc,hf⟩ := ih (S \ N x) (sdiff_subset.trans hs) (by
      cases d with
      | zero => exact Or.inl rfl
      | succ j =>
        right
        rw [Nat.succ_mul] at hw
        simp only [Nat.add_sub_cancel]
        have h := card_le_card_sdiff_add_card (s := S) (t := N x)
        have he := ins.cap x hq
        omega)
    have skip : ∀ y ∈ T, y ∉ N x := fun y hy => (mem_sdiff.mp (ht hy)).2
    have sub := ht.trans sdiff_subset
    exact ⟨insert x T,insert_subset hx sub,
      by rw [card_insert_of_notMem (fun h => skip x h (ins.self x hq)),hc],
      push_free ins hq (sub.trans hs) skip hf⟩

lemma avoid_edge (ins : Instance Q N D) {d : ℕ} (hw : d*(D+1) < Q.card)
    (hd : d ≠ 0) (hex : 2*d < Q.card) {a b : ℝ} (ha : a ∈ Q) (hab : a ≠ b) :
    ∃ S ⊆ Q, S.card = d+1 ∧ Free N S ∧ (a ∉ S ∨ b ∉ S) := by
  by_cases h : ∃ x ∈ Q, x ≠ a ∧ x ∈ N a
  · obtain ⟨x,hx,ne,hn⟩ := h
    have aa := ins.sym x hx a ha hn
    obtain ⟨T,ht,hc,hf⟩ := greedy_free ins d (Q \ N x) sdiff_subset (by
      right
      have h := card_le_card_sdiff_add_card (s := Q) (t := N x)
      have he := ins.cap x hx
      have heq : d*(D+1) = (d-1)*(D+1)+(D+1) := by
        rw [← Nat.succ_mul, show (d-1).succ = d by omega]
      omega)
    have skip : ∀ y ∈ T, y ∉ N x := fun y hy => (mem_sdiff.mp (ht hy)).2
    have sub := ht.trans sdiff_subset
    refine ⟨insert x T,insert_subset hx sub,?_,push_free ins hx sub skip hf,Or.inl ?_⟩
    · rw [card_insert_of_notMem (fun h => skip x h (ins.self x hx)),hc]
    · simp [Ne.symm ne,show a ∉ T from fun h => skip a h aa]
  · have heq : d*(D+1) = (d-1)*(D+1)+(D+1) := by
      rw [← Nat.succ_mul, show (d-1).succ = d by omega]
    obtain ⟨T,ht,hc,hf⟩ := greedy_free ins d (Q \ {a,b}) sdiff_subset (by
      right
      have hl := card_le_card_sdiff_add_card (s := Q) (t := ({a,b} : Finset ℝ))
      rw [card_pair hab] at hl
      by_cases hz : D = 0
      · subst D; simp only [zero_add,mul_one] at *; omega
      · omega)
    have sub := ht.trans sdiff_subset
    have dis : ∀ y ∈ T, y ≠ a ∧ y ≠ b := by
      intro y hy
      simpa using (mem_sdiff.mp (ht hy)).2
    have skip : ∀ y ∈ T, y ∉ N a :=
      fun y hy e => h ⟨y,sub hy,(dis y hy).1,e⟩
    refine ⟨insert a T,insert_subset ha sub,?_,push_free ins ha sub skip hf,Or.inr ?_⟩
    · rw [card_insert_of_notMem (fun h => (dis a h).1 rfl),hc]
    · simp [Ne.symm hab,show b ∉ T from fun hb => (dis b hb).2 rfl]
#print axioms avoid_edge
end
end GN53.Full

end AuditFreePick

section AuditThreePair

open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 2600000

lemma sep_two {x y : ℝ} (hx : 2 ≤ x) (hg : 1 ≤ y-x) (hu : 1 ≤ 2*x-y) :
    Sep 2 {x,y} := by
  have ne : x ≠ y := by linarith
  intro c hc hn
  have h0 : c x ≠ 0 ∨ c y ≠ 0 := by simpa using hn
  have cx : -2 ≤ c x ∧ c x ≤ 2 := by simpa using abs_le.mp (hc x (by simp))
  have cy : -2 ≤ c y ∧ c y ≤ 2 := by simpa using abs_le.mp (hc y (by simp))
  rw [sum_insert (by simp [ne]),sum_singleton]
  by_contra! lt
  obtain ⟨hl,hr⟩ := abs_lt.mp lt
  generalize c x = i at cx h0 hl hr
  generalize c y = j at cy h0 hl hr
  obtain ⟨il,iu⟩ := cx
  obtain ⟨jl,ju⟩ := cy
  interval_cases i <;> interval_cases j <;> norm_num at h0 <;> norm_num at hl <;> norm_num at hr <;> linarith

lemma ternary_pairs {Q N D} (ins : Instance Q N D) {a b : ℝ}
    (lo : ∀ x ∈ Q, a ≤ x) (hi : ∀ x ∈ Q, x ≤ b) (ha : a ∈ Q) (hb : b ∈ Q)
    {s : Finset ℝ} (sub : s ⊆ Q) (omitPair : a ∉ s ∨ b ∉ s) : pairsOK 2 s := by
  obtain ⟨X,hX,band⟩ := ins.band
  have key : ∀ x ∈ s, ∀ y ∈ s, x < y → Sep 2 {x,y} := by
    intro x hx y hy hxy
    have hxq := sub hx
    have hyq := sub hy
    have g := ins.dist y hyq x hxq hxy.ne'
    rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at g
    refine sep_two (hX.trans (band x hxq).1) g ?_
    rcases omitPair with h|h
    · have w := ins.dist x hxq a ha (by rintro rfl; contradiction)
      rw [abs_of_nonneg (sub_nonneg.mpr (lo x hxq))] at w
      linarith [(band a ha).1,(band y hyq).2]
    · have w := ins.dist b hb y hyq (by rintro rfl; contradiction)
      rw [abs_of_nonneg (sub_nonneg.mpr (hi y hyq))] at w
      linarith [(band x hxq).1,(band b hb).2]
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · exact key x hx y hy h
  · simp only [insert_eq_of_mem (mem_singleton_self x)]
    intro c _ hn
    have hz : c x ≠ 0 := by simpa using hn
    have hc : (1:ℝ) ≤ |(c x:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |c x| by have ht := abs_pos.mpr hz; omega)
    rw [sum_singleton,abs_mul]
    exact one_le_mul_of_one_le_of_one_le hc (by linarith [le_abs_self x,(band x (sub hx)).1])
  · rw [pair_comm]
    exact key y hy x hx h

#print axioms ternary_pairs
end
end GN53.Full

end AuditThreePair

section AuditTernary


open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1700000

lemma ternary_binary {Q N D d} (ins : Instance Q N D) (hd : 2 ≤ d)
    (hm : 3^d ≤ Q.card) (hw : (d-1)*(D+1) < Q.card) : Binary Q N 2 d := by
  have pow : ∀ j : ℕ, 2*j < 3^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hex := lt_of_lt_of_le (pow d) hm
  have hq : Q.Nonempty := card_pos.mp (by omega)
  let a := Q.min' hq
  let b := Q.max' hq
  have ha : a ∈ Q := min'_mem Q hq
  have hb : b ∈ Q := max'_mem Q hq
  have lo : ∀ x ∈ Q, a ≤ x := fun x hx => min'_le Q x hx
  have hi : ∀ x ∈ Q, x ≤ b := fun x hx => le_max' Q x hx
  have ne : a ≠ b := by
    intro he
    have hs : Q ⊆ {a} := fun x hx => mem_singleton.mpr
      (le_antisymm ((hi x hx).trans he.ge) (lo x hx))
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  obtain ⟨S,sub,hc,hf,omitPair⟩ := avoid_edge ins hw (by omega) (by omega) ha ne
  exact ⟨S,sub,by omega,hf,ternary_pairs ins lo hi ha hb sub omitPair⟩

theorem ternary :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*3^d ≤ Q.card → (d-1)*(D+1) < Q.card → Goal Q N 2 d := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=2) (by decide) 0
  refine ⟨K,max t 2,hK,?_⟩
  intro Q N D d ins hd hm hw
  have hm' : 3^d ≤ Q.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add,Nat.mul_one] at hw; omega
  exact (h Q N D d ins ((le_max_left _ _).trans hd) hm
    (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
      (ternary_binary ins ((le_max_right _ _).trans hd) hm' hw)
#print axioms ternary
end
end GN53.Full

end AuditTernary

section AuditSharp

namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem blocks (r D : ℕ) :
    ∃ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N D ∧ Q.card = r*(D+1) ∧
    ∀ B : ℕ, ¬ Goal Q N B (r+1) := by
  let m := r*(D+1)
  let X : ℝ := m+2
  let f : ℕ → ℝ := fun i => X+i
  let Q := (range m).image f
  let tag : ℝ → ℕ := fun x => ⌊x-X⌋₊ / (D+1)
  let N : ℝ → Finset ℝ := fun x => Q.filter (fun y => tag y = tag x)
  have tagf (i : ℕ) : tag (f i) = i / (D+1) := by simp [tag,f]
  have bound : ∀ x ∈ Q, tag x < r := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [tagf,Nat.div_lt_iff_lt_mul (by omega)]
    exact mem_range.mp hi
  have inj : Function.Injective f := by
    intro i j h
    simpa [f] using h
  refine ⟨Q,N,?_,?_,?_⟩
  · constructor
    · refine ⟨X,by unfold X; linarith [Nat.cast_nonneg (α:=ℝ) m],?_⟩
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have lt : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
      unfold f X
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
    · intro x hx y hy hxy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      have ne : i ≠ j := fun e => hxy (congrArg f e)
      unfold f
      rcases lt_or_gt_of_ne ne with h|h
      · have le : (i:ℝ)+1 ≤ j := by exact_mod_cast h
        linarith [neg_le_abs (X+i-(X+j))]
      · have le : (j:ℝ)+1 ≤ i := by exact_mod_cast h
        linarith [le_abs_self (X+i-(X+j))]
    · intro x _
      let g := fun j : ℕ => f (j+(D+1)*tag x)
      have sub : N x ⊆ (range (D+1)).image g := by
        intro y hy
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        rw [tagf] at he
        exact mem_image.mpr ⟨i%(D+1),mem_range.mpr (Nat.mod_lt _ (by omega)),
          by unfold g; rw [← he,Nat.mod_add_div]⟩
      exact (card_le_card sub).trans (card_image_le.trans (card_range _).le)
    · exact fun x _ => filter_subset _ _
    · exact fun x hx => mem_filter.mpr ⟨hx,rfl⟩
    · exact fun x _ y hy h => mem_filter.mpr ⟨hy,(mem_filter.mp h).2.symm⟩
  · exact (card_image_of_injective _ inj).trans (card_range _)
  · rintro B ⟨s,hs,hc,hf,_⟩
    have hi : Set.InjOn tag (s : Set ℝ) := by
      intro x hx y hy h
      exact hf y hy x hx (mem_filter.mpr ⟨hs hx,h⟩)
    have sub : s.image tag ⊆ range r := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (bound x (hs hx))
    have h := card_le_card sub
    rw [card_image_iff.mpr hi,hc,card_range] at h
    omega

def Threshold (B d D m : ℕ) : Prop :=
  ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N D → m ≤ Q.card → Goal Q N B d

theorem ternary_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d D : ℕ, d₀ ≤ d → K*3^d ≤ (d-1)*(D+1)+1 →
      ∀ m : ℕ, Threshold 2 d D m ↔ (d-1)*(D+1) < m := by
  obtain ⟨K,t,hK,h⟩ := ternary
  refine ⟨K,max t 1,hK,?_⟩
  intro d D hd he m
  constructor
  · intro ht
    by_contra! le
    obtain ⟨Q,N,ins,card,bad⟩ := blocks (d-1) D
    have e : d-1+1 = d := by omega
    rw [e] at bad
    exact bad 2 (ht Q N ins (le.trans card.ge))
  · intro lt Q N ins hm
    exact h Q N D d ins ((le_max_left _ _).trans hd) (by omega) (by omega)

#print axioms blocks
#print axioms ternary_exact
end
end GN53.Full

end AuditSharp

section AuditWords

namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1800000

def WordGap (b : ℕ) (s : Finset ℝ) (L : ℝ) : Prop :=
  ∀ u v : ℝ → ℕ, (∀ x ∈ s, u x < b ∧ v x < b) → (∃ x ∈ s, u x ≠ v x) →
    ∀ r : ℝ, L ≤ r → ∀ z : ℤ,
      1 ≤ |(∑ x ∈ s, (u x:ℝ)*x) - (∑ x ∈ s, (v x:ℝ)*x) + z*r|

theorem words_of_ring {B s L} (h : RingSep B s L) : WordGap (B+1) s L := by
  intro u v bound ne r hr z
  let c := fun x => (u x : ℤ) - v x
  have hc : ∀ x ∈ s, |c x| ≤ (B:ℤ) := by
    intro x hx
    have := bound x hx
    unfold c
    rw [abs_le]
    omega
  obtain ⟨x,hx,hne⟩ := ne
  have hh := h c hc ⟨x,hx,by unfold c;omega⟩ r hr z
  simpa only [c,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib] using hh

theorem ternary_words :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*3^d ≤ Q.card → (d-1)*(D+1) < Q.card →
    ∃ s ⊆ Q, s.card = d ∧ Free N s ∧
      ∀ X : ℝ, 0 ≤ X → (∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) → WordGap 3 s (4*d*X+1) := by
  obtain ⟨K,t,hK,h⟩ := ternary
  refine ⟨K,t,hK,?_⟩
  intro Q N D d ins hd hm hw
  obtain ⟨s,hs,hc,hf,hp⟩ := h Q N D d ins hd hm hw
  refine ⟨s,hs,hc,hf,?_⟩
  intro X hx band
  have hh := words_of_ring (uniform_moduli hx (fun x hh => band x (hs hh)) hp)
  rw [hc] at hh
  norm_num at hh
  exact hh

#print axioms words_of_ring
#print axioms ternary_words
end
end GN53.Full

end AuditWords

section AuditBinarySharp

namespace GN53.Full
open Finset
noncomputable section
set_option maxHeartbeats 1600000

lemma binary_pair {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hg : x ≠ y → 1 ≤ |x-y|) : Sep 1 {x,y} := by
  by_cases he : x = y
  · subst y
    simp only [insert_eq_of_mem (mem_singleton_self x)]
    intro c _ hn
    have hz : c x ≠ 0 := by simpa using hn
    have hc : (1:ℝ) ≤ |(c x:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |c x| by have ht := abs_pos.mpr hz; omega)
    rw [sum_singleton,abs_mul]
    exact one_le_mul_of_one_le_of_one_le hc (by linarith [le_abs_self x])
  have h := hg he
  intro c hc hn
  have h0 : c x ≠ 0 ∨ c y ≠ 0 := by simpa using hn
  have cx : -1 ≤ c x ∧ c x ≤ 1 := by simpa using abs_le.mp (hc x (by simp))
  have cy : -1 ≤ c y ∧ c y ≤ 1 := by simpa using abs_le.mp (hc y (by simp))
  rw [sum_insert (by simp [he]),sum_singleton]
  by_contra! lt
  obtain ⟨hl,hr⟩ := abs_lt.mp lt
  generalize c x = i at cx h0 hl hr
  generalize c y = j at cy h0 hl hr
  obtain ⟨il,iu⟩ := cx
  obtain ⟨jl,ju⟩ := cy
  interval_cases i <;> interval_cases j <;> norm_num at h0 <;> norm_num at hl <;>
    norm_num at hr <;> rcases le_abs.mp h with h|h <;> linarith

theorem binary_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d D : ℕ, d₀ ≤ d → K*2^d ≤ (d-1)*(D+1)+1 →
      ∀ m : ℕ, Threshold 1 d D m ↔ (d-1)*(D+1) < m := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=1) (by decide) 0
  refine ⟨K,max t 1,hK,?_⟩
  intro d D hd he m
  constructor
  · intro ht
    by_contra! le
    obtain ⟨Q,N,ins,card,bad⟩ := blocks (d-1) D
    have e : d-1+1 = d := by omega
    rw [e] at bad
    exact bad 1 (ht Q N ins (le.trans card.ge))
  · intro lt Q N ins hm
    have hw := lt.trans_le hm
    have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add,Nat.mul_one] at hw; omega
    apply (h Q N D d ins ((le_max_left _ _).trans hd) (show K*2^d ≤ Q.card by omega)
      (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
    obtain ⟨s,hs,hc,hf⟩ := greedy_free ins d Q Subset.rfl (Or.inr hw)
    obtain ⟨X,hX,band⟩ := ins.band
    refine ⟨s,hs,hc,hf,?_⟩
    intro x hx y hy
    exact binary_pair (hX.trans (band x (hs hx)).1) (hX.trans (band y (hs hy)).1)
      (ins.dist x (hs hx) y (hs hy))

theorem all_base_bounds {B : ℕ} (hb : 1 ≤ B) :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d D : ℕ, d₀ ≤ d →
      (∀ m, Threshold B d D m → (d-1)*(D+1) < m) ∧
      Threshold B d D (max (K*(B+1)^d) ((d-1)*D + D / d^2 + 1)) := by
  obtain ⟨K,t,hK,h⟩ := linear hb
  refine ⟨K,max t 1,hK,?_⟩
  intro d D hd
  have dp : 0 < d := by omega
  constructor
  · intro m ht
    by_contra! le
    obtain ⟨Q,N,ins,card,bad⟩ := blocks (d-1) D
    have e : d-1+1 = d := by omega
    rw [e] at bad
    exact bad B (ht Q N ins (le.trans card.ge))
  · intro Q N ins hm
    apply h Q N D d ins ((le_max_left _ _).trans hd) ((le_max_left _ _).trans hm)
    have hsize := (le_max_right _ _).trans hm
    have hq : D < (D/d^2+1)*d^2 :=
      (Nat.div_lt_iff_lt_mul (by positivity : 0 < d^2)).mp (Nat.lt_succ_self _)
    rw [Nat.mul_comm _ (d^2)] at hq
    unfold Room
    apply le_trans _ (Nat.mul_le_mul_left (d^2) hsize)
    rw [Nat.add_assoc,Nat.mul_add]
    exact Nat.add_le_add_left hq.le _

#print axioms binary_exact
#print axioms all_base_bounds
end
end GN53.Full

end AuditBinarySharp

section AuditUnits

open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 2000000

def GapAt (b : ℕ) (s : Finset ℝ) (k L : ℝ) : Prop :=
  ∀ u v : ℝ → ℕ, (∀ x ∈ s, u x < b ∧ v x < b) → (∃ x ∈ s, u x ≠ v x) →
    ∀ r : ℝ, L ≤ r → ∀ z : ℤ,
      k ≤ |(∑ x ∈ s, (u x:ℝ)*x) - (∑ x ∈ s, (v x:ℝ)*x) + z*r|

lemma rescale {s : Finset ℝ} {k L : ℝ} {b : ℕ} (hk : 0 < k) (h : WordGap b s L) :
    GapAt b (s.image (fun x => k*x)) k (k*L) := by
  intro u v hb ne r hr z
  let g := fun x : ℝ => k*x
  have inj : Function.Injective g := fun _ _ e => mul_left_cancel₀ hk.ne' e
  have H : ∀ y ∈ s, u (g y) < b ∧ v (g y) < b :=
    fun y hy => hb _ (mem_image_of_mem g hy)
  obtain ⟨x,hx,hn⟩ := ne
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have H' := h (u ∘ g) (v ∘ g) H ⟨y,hy,hn⟩ (r/k)
    ((le_div_iff₀ hk).mpr (by rw [mul_comm];exact hr)) z
  have bound := mul_le_mul_of_nonneg_left H' hk.le
  rw [mul_one,show ∀ w : ℝ, k*|w| = |k*w| from fun w => by rw [abs_mul,abs_of_pos hk]] at bound
  have eq (a : ℝ → ℕ) : (∑ x ∈ s.image g, (a x : ℝ)*x) =
      k * ∑ x ∈ s, ((a ∘ g) x : ℝ)*x := by
    rw [sum_image inj.injOn,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Function.comp_apply,g]
    ring
  change k ≤ |(∑ x ∈ s.image g, (u x:ℝ)*x) - (∑ x ∈ s.image g, (v x:ℝ)*x) + z*r|
  rw [eq,eq]
  convert bound using 2
  field_simp


theorem ternary_units :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ) (k X : ℝ),
    0 < k → 2*k ≤ X → (∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) →
    (∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → k ≤ |x-y|) →
    (∀ x ∈ Q, (N x).card ≤ D+1) → (∀ x ∈ Q, N x ⊆ Q) →
    (∀ x ∈ Q, x ∈ N x) → (∀ x ∈ Q, ∀ y ∈ Q, x ∈ N y → y ∈ N x) →
    d₀ ≤ d → K*3^d ≤ Q.card → (d-1)*(D+1) < Q.card →
    ∃ s ⊆ Q, s.card = d ∧ Free N s ∧ GapAt 3 s k (4*d*X+k) := by
  obtain ⟨K,t,hK,h⟩ := ternary_words
  refine ⟨K,t,hK,?_⟩
  intro Q N D d k X hk hX band dist cap inside self sym hd hm hw
  let f := fun x : ℝ => x/k
  let g := fun x : ℝ => k*x
  let P := Q.image f
  let A := fun y => (N (g y)).image f
  have gf (x : ℝ) : g (f x) = x := mul_div_cancel₀ x hk.ne'
  have fg (x : ℝ) : f (g x) = x := by unfold f g; field_simp
  have fi : Function.Injective f := Function.LeftInverse.injective gf
  have gi : Function.Injective g := Function.LeftInverse.injective fg
  have pc : P.card = Q.card := card_image_of_injective Q fi
  have back : ∀ x ∈ P, g x ∈ Q := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rwa [gf]
  have ax (x y : ℝ) : y ∈ A x ↔ g y ∈ N (g x) := by
    constructor
    · intro hh
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
      rwa [gf]
    · intro hh
      simpa only [fg] using mem_image_of_mem f hh
  have pb : ∀ x ∈ P, X/k ≤ x ∧ x ≤ 2*(X/k) := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    rw [← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (band z hz).1 hk.le,
      div_le_div_of_nonneg_right (band z hz).2 hk.le⟩
  have ins : Instance P A D := by
    constructor
    · exact ⟨X/k,(le_div_iff₀ hk).mpr hX,pb⟩
    · intro x hx y hy ne
      have w := dist _ (back x hx) _ (back y hy) (gi.ne ne)
      unfold g at w
      rw [← mul_sub,abs_mul,abs_of_pos hk] at w
      exact le_of_mul_le_mul_left (by simpa only [mul_one] using w : k*1 ≤ k*|x-y|) hk
    · exact fun x hx => card_image_le.trans (cap _ (back x hx))
    · exact fun x hx => image_mono f (inside _ (back x hx))
    · exact fun x hx => (ax _ _).mpr (self _ (back x hx))
    · exact fun x hx y hy e => (ax _ _).mpr (sym _ (back x hx) _ (back y hy) ((ax _ _).mp e))
  obtain ⟨s,hs,hc,hf,hg⟩ := h P A D d ins hd (by rwa [pc]) (by rwa [pc])
  refine ⟨s.image g,?_,(card_image_of_injective _ gi).trans hc,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact back _ (hs hy)
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact congrArg g (hf i hi j hj ((ax _ _).mpr e))
  · have w := rescale hk (hg (X/k) (div_nonneg (by linarith) hk.le) pb)
    rw [show k*(4*(d:ℝ)*(X/k)+1) = 4*d*X+k by field_simp] at w
    exact w
#print axioms ternary_units
end
end GN53.Full

end AuditUnits

section AuditRatioBlock

open Finset
namespace GN53.Full.Ratio
noncomputable section
set_option maxHeartbeats 3000000

theorem invalid {B : ℕ} (hB : 3 ≤ B) {x y : ℝ} (ne : x ≠ y)
    (rel : 3*x = 2*y) : ¬ Sep B {x,y} := by
  intro h
  let c := fun z : ℝ => if z=x then (3:ℤ) else -2
  have b : ∀ z ∈ ({x,y} : Finset ℝ), |c z| ≤ (B:ℤ) := by
    intro z _
    unfold c
    split <;> norm_num <;> omega
  have w := h c b ⟨x,by simp,by simp [c]⟩
  rw [sum_insert (by simp [ne]),sum_singleton] at w
  norm_num [c,ne.symm] at w
  rw [show 3*x + -(2*y) = 0 by linarith] at w
  norm_num at w

abbrev Idx (r t : ℕ) := Fin r × Fin (t+1) × Bool
variable {r t : ℕ}
def size (r t : ℕ) : ℕ := r*(t+1)
def num (i : Idx r t) := i.1.val*(t+1)+i.2.1.val
def val (i : Idx r t) : ℕ := (if i.2.2 then 3 else 2)*(4*size r t+num i)
def pt (i : Idx r t) : ℝ := val i
def mate (i : Idx r t) : Idx r t := (i.1,i.2.1,!i.2.2)

lemma num_lt (i : Idx r t) : num i < size r t := by
  have hl := Nat.mul_le_mul_right (t+1) (show i.1.val+1 ≤ r from i.1.isLt)
  rw [Nat.succ_mul] at hl
  unfold num size
  have ht := i.2.1.isLt
  omega

lemma num_inj {i j : Idx r t} (h : num i = num j) : i.1=j.1 ∧ i.2.1=j.2.1 := by
  have hi := i.2.1.isLt
  have hj := j.2.1.isLt
  unfold num at h
  have e : i.1.val = j.1.val := by
    rcases lt_trichotomy i.1.val j.1.val with lt|eq|gt
    · have hl := Nat.mul_le_mul_right (t+1) (show i.1.val+1 ≤ j.1.val from lt)
      rw [Nat.succ_mul] at hl
      omega
    · exact eq
    · have hl := Nat.mul_le_mul_right (t+1) (show j.1.val+1 ≤ i.1.val from gt)
      rw [Nat.succ_mul] at hl
      omega
  rw [e] at h
  exact ⟨Fin.ext e,Fin.ext (by omega)⟩

lemma pt_inj : Function.Injective (pt (r:=r) (t:=t)) := by
  intro i j h
  unfold pt at h
  have e : val i = val j := by exact_mod_cast h
  have hi := num_lt i
  have hj := num_lt j
  have ee : num i = num j ∧ i.2.2 = j.2.2 := by
    unfold val at e
    cases hh : i.2.2 <;> cases hg : j.2.2 <;> simp [hh,hg] at e ⊢ <;> omega
  obtain ⟨f,g⟩ := num_inj ee.1
  exact Prod.ext f (Prod.ext g ee.2)

lemma pt_band (i : Idx r t) :
    8*(size r t:ℝ) ≤ pt i ∧ pt i ≤ 2*(8*(size r t:ℝ)) := by
  have hi := num_lt i
  unfold pt
  exact_mod_cast (show 8*size r t ≤ val i ∧ val i ≤ 2*(8*size r t) by
    unfold val
    split <;> omega)

lemma pt_gap (i j : Idx r t) (hne : pt i ≠ pt j) : 1 ≤ |pt i-pt j| := by
  have ne : val i ≠ val j := fun e => hne (congrArg Nat.cast e)
  unfold pt
  rcases lt_or_gt_of_ne ne with h|h
  · have hle : (val i:ℝ)+1 ≤ val j := by exact_mod_cast h
    linarith [neg_le_abs ((val i:ℝ)-val j)]
  · have hle : (val j:ℝ)+1 ≤ val i := by exact_mod_cast h
    linarith [le_abs_self ((val i:ℝ)-val j)]

lemma mate_ne (i : Idx r t) : mate i ≠ i := by
  intro h
  have e := congrArg (fun z : Idx r t => z.2.2) h
  change (!i.2.2) = i.2.2 at e
  cases he : i.2.2 <;> simp [he] at e

lemma bad_mate {B : ℕ} (hb : 3 ≤ B) (i : Idx r t) : ¬ Sep B {pt i,pt (mate i)} := by
  have ne := pt_inj.ne (mate_ne i)
  cases he : i.2.2
  · apply invalid hb ne.symm
    simp [pt,val,mate,num,he]
    ring
  · rw [pair_comm]
    apply invalid hb ne
    simp [pt,val,mate,num,he]
    ring
#print axioms bad_mate
end
end GN53.Full.Ratio

end AuditRatioBlock

section AuditRatioBound

namespace GN53.Full.Ratio
open Finset
noncomputable section
set_option maxHeartbeats 2200000

theorem ratio_blocks (r t : ℕ) (hr : 0 < r) :
    ∃ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N (2*t) ∧
    Q.card = r*(2*t+2) ∧ ∀ B : ℕ, 3 ≤ B → ¬ Goal Q N B (r+1) := by
  let : NeZero r := ⟨hr.ne'⟩
  let P := (univ : Finset (Idx r t)).image pt
  let key : ℝ → Idx r t := Function.invFun pt
  have left : ∀ i : Idx r t, key (pt i) = i := Function.leftInverse_invFun pt_inj
  have right : ∀ x ∈ P, pt (key x) = x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [left]
  let row := fun i : Idx r t =>
    (univ : Finset (Fin (t+1) × Bool)).image (fun j => (i.1,j))
  have row_mem (i j : Idx r t) : j ∈ row i ↔ j.1 = i.1 := by
    simp [row,Prod.ext_iff,eq_comm]
  let N := fun x : ℝ => ((row (key x)).erase (mate (key x))).image pt
  have edge (i j : Idx r t) : pt j ∈ N (pt i) ↔ j ≠ mate i ∧ j.1 = i.1 := by
    unfold N
    rw [left]
    constructor
    · intro h
      obtain ⟨u,hu,e⟩ := mem_image.mp h
      rw [← pt_inj e,← row_mem]
      exact mem_erase.mp hu
    · rintro ⟨hne,he⟩
      exact mem_image_of_mem pt (mem_erase.mpr ⟨hne,(row_mem _ _).mpr he⟩)
  have ins : Instance P N (2*t) := by
    constructor
    · refine ⟨8*(size r t:ℝ),?_,?_⟩
      · have hp : 1 ≤ (size r t:ℝ) := by
          exact_mod_cast (show 1 ≤ size r t by unfold size; exact Nat.mul_pos hr (by omega))
        linarith
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact pt_band i
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact pt_gap i j
    · intro x _
      apply card_image_le.trans
      have hmem : mate (key x) ∈ row (key x) := (row_mem _ _).mpr rfl
      rw [card_erase_of_mem hmem]
      have hu : (row (key x)).card ≤ (t+1)*2 := by
        unfold row
        apply card_image_le.trans
        simp
      omega
    · intro x _
      exact image_mono pt (subset_univ _)
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (edge i i).mpr ⟨(mate_ne i).symm,rfl⟩
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [edge,edge]
      rintro ⟨hne,eq⟩
      refine ⟨?_,eq.symm⟩
      intro e
      apply hne
      rw [e]
      simp [mate]
  refine ⟨P,N,ins,?_,?_⟩
  · unfold P
    rw [card_image_of_injective _ pt_inj]
    simp only [card_univ,Idx,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · rintro B hb ⟨s,hs,hc,hf,hp⟩
    let tag := fun x => (key x).1
    have inj : Set.InjOn tag (s : Set ℝ) := by
      intro x hx y hy eq
      have piece : Sep B {x,y} := hereditary hp (insert_subset hx (singleton_subset_iff.mpr hy))
      by_cases em : key y = mate (key x)
      · have ey : pt (mate (key x)) = y := by rw [← em,right y (hs hy)]
        have hm := bad_mate hb (key x)
        rw [ey,right x (hs hx)] at hm
        exact (hm piece).elim
      · have adj := (edge (key x) (key y)).mpr ⟨em,eq.symm⟩
        rw [right x (hs hx),right y (hs hy)] at adj
        exact (hf x hx y hy adj).symm
    have count := card_le_univ (s.image tag)
    rw [card_image_iff.mpr inj,hc,Fintype.card_fin] at count
    omega

theorem ratio_lower {r t B m : ℕ} (hr : 0 < r) (hb : 3 ≤ B)
    (h : Threshold B (r+1) (2*t) m) : r*(2*t+2) < m := by
  obtain ⟨P,N,ins,card,bad⟩ := ratio_blocks r t hr
  by_contra! le
  exact bad B hb (h P N ins (le.trans card.ge))
#print axioms ratio_lower
end
end GN53.Full.Ratio

end AuditRatioBound

section AuditFourPair

open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 2600000

lemma sep_four {x y : ℝ} (hx : 2 ≤ x) (hg : 1 ≤ y-x) (hu : 1 ≤ 2*x-y) (hu' : 1 ≤ |3*x-2*y|) :
    Sep 3 {x,y} := by
  have ne : x ≠ y := by linarith
  intro c hc hn
  have h0 : c x ≠ 0 ∨ c y ≠ 0 := by simpa using hn
  have cx : -3 ≤ c x ∧ c x ≤ 3 := by simpa using abs_le.mp (hc x (by simp))
  have cy : -3 ≤ c y ∧ c y ≤ 3 := by simpa using abs_le.mp (hc y (by simp))
  rw [sum_insert (by simp [ne]),sum_singleton]
  by_contra! lt
  obtain ⟨hl,hr⟩ := abs_lt.mp lt
  generalize c x = i at cx h0 hl hr
  generalize c y = j at cy h0 hl hr
  obtain ⟨il,iu⟩ := cx
  obtain ⟨jl,ju⟩ := cy
  interval_cases i <;> interval_cases j <;> norm_num at h0 <;> norm_num at hl <;> norm_num at hr <;> rcases le_abs.mp hu' with uu|uu <;> linarith

lemma four_pairs {Q N D} (ins : Instance Q N D) {a b : ℝ}
    (lo : ∀ x ∈ Q, a ≤ x) (hi : ∀ x ∈ Q, x ≤ b) (ha : a ∈ Q) (hb : b ∈ Q)
    {s : Finset ℝ} (sub : s ⊆ Q) (omitPair : a ∉ s ∨ b ∉ s) 
    (ok : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ |3*x-2*y|) : pairsOK 3 s := by
  obtain ⟨X,hX,band⟩ := ins.band
  have key : ∀ x ∈ s, ∀ y ∈ s, x < y → Sep 3 {x,y} := by
    intro x hx y hy hxy
    have hxq := sub hx
    have hyq := sub hy
    have g := ins.dist y hyq x hxq hxy.ne'
    rw [abs_of_nonneg (sub_nonneg.mpr hxy.le)] at g
    refine sep_four (hX.trans (band x hxq).1) g ?_ (ok x hx y hy hxy.ne)
    rcases omitPair with h|h
    · have w := ins.dist x hxq a ha (by rintro rfl; contradiction)
      rw [abs_of_nonneg (sub_nonneg.mpr (lo x hxq))] at w
      linarith [(band a ha).1,(band y hyq).2]
    · have w := ins.dist b hb y hyq (by rintro rfl; contradiction)
      rw [abs_of_nonneg (sub_nonneg.mpr (hi y hyq))] at w
      linarith [(band x hxq).1,(band b hb).2]
  intro x hx y hy
  rcases lt_trichotomy x y with h|rfl|h
  · exact key x hx y hy h
  · simp only [insert_eq_of_mem (mem_singleton_self x)]
    intro c _ hn
    have hz : c x ≠ 0 := by simpa using hn
    have hc : (1:ℝ) ≤ |(c x:ℝ)| := by
      exact_mod_cast (show (1:ℤ) ≤ |c x| by have ht := abs_pos.mpr hz; omega)
    rw [sum_singleton,abs_mul]
    exact one_le_mul_of_one_le_of_one_le hc (by linarith [le_abs_self x,(band x (sub hx)).1])
  · rw [pair_comm]
    exact key y hy x hx h

#print axioms four_pairs
end
end GN53.Full

end AuditFourPair

section AuditFourGraph

open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1800000

lemma big_band {Q N D} (ins : Instance Q N D) (hm : 11 ≤ Q.card) {X : ℝ}
    (hx : 2 ≤ X) (band : ∀ x ∈ Q, X ≤ x ∧ x ≤ 2*X) : 5 ≤ X := by
  by_contra! lt
  let f := fun x : ℝ => ⌊x⌋₊
  have bounds (x : ℝ) (h : x ∈ Q) : (f x:ℝ) ≤ x ∧ x < f x + (1:ℝ) := by
    exact ⟨Nat.floor_le (by linarith [(band x h).1]),Nat.lt_floor_add_one _⟩
  have inj : Set.InjOn f (Q : Set ℝ) := by
    intro x hx y hy he
    have l := bounds x hx
    rw [he] at l
    have l' := bounds y hy
    by_contra ne
    rcases le_abs.mp (ins.dist x hx y hy ne) with h|h <;> linarith
  have sub : Q.image f ⊆ range 10 := by
    intro z hz
    obtain ⟨x,h,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (by exact_mod_cast (show (f x:ℝ) < 10 by linarith [(bounds x h).1,(band x h).2]))
  have h := card_le_card sub
  rw [card_image_iff.mpr inj,card_range] at h
  omega

def ratioSet (Q : Finset ℝ) (x : ℝ) :=
  Q.filter (fun y => |3*x-2*y| < 1 ∨ |3*y-2*x| < 1)

lemma match_ratio {Q N D} (ins : Instance Q N D) (hm : 11 ≤ Q.card) (x : ℝ) :
    (ratioSet Q x).card ≤ 1 := by
  obtain ⟨X,hx,band⟩ := ins.band
  have h5 := big_band ins hm hx band
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨h1,h2⟩ := mem_filter.mp hy
  obtain ⟨h3,h4⟩ := mem_filter.mp hz
  obtain ⟨yl,yu⟩ := band y h1
  obtain ⟨zl,zu⟩ := band z h3
  by_contra ne
  have g := ins.dist y h1 z h3 ne
  simp only [abs_lt] at h2 h4
  rcases h2 with h|h <;> rcases h4 with h'|h' <;>
    rcases le_abs.mp g with a|a <;> linarith

def augmented (Q : Finset ℝ) (N : ℝ → Finset ℝ) (x : ℝ) := N x ∪ ratioSet Q x

lemma augmented_ok {Q N D} (ins : Instance Q N D) (hm : 11 ≤ Q.card) :
    Instance Q (augmented Q N) (D+1) := by
  refine ⟨ins.band,ins.dist,?_,?_,?_,?_⟩
  · intro x hx
    exact (card_union_le _ _).trans (Nat.add_le_add (ins.cap x hx) (match_ratio ins hm x))
  · exact fun x hx => union_subset (ins.inside x hx) (filter_subset _ _)
  · exact fun x hx => mem_union_left _ (ins.self x hx)
  · intro x hx y hy h
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (ins.sym x hx y hy h)
    · exact mem_union_right _ (mem_filter.mpr ⟨hy,(mem_filter.mp h).2.symm⟩)

#print axioms augmented_ok
end
end GN53.Full

end AuditFourGraph

section AuditFour

open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 1700000

lemma four_binary {Q N D d} (ins : Instance Q N D) (hd : 2 ≤ d)
    (hm : 4^d ≤ Q.card) (hw : (d-1)*(D+2) < Q.card) : Binary Q N 3 d := by
  have pow : ∀ j : ℕ, 2*j < 4^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hex := lt_of_lt_of_le (pow d) hm
  have hq : Q.Nonempty := card_pos.mp (by omega)
  let a := Q.min' hq
  let b := Q.max' hq
  have ha : a ∈ Q := min'_mem Q hq
  have hb : b ∈ Q := max'_mem Q hq
  have lo : ∀ x ∈ Q, a ≤ x := fun x hx => min'_le Q x hx
  have hi : ∀ x ∈ Q, x ≤ b := fun x hx => le_max' Q x hx
  have ne : a ≠ b := by
    intro he
    have hs : Q ⊆ {a} := fun x hx => mem_singleton.mpr
      (le_antisymm ((hi x hx).trans he.ge) (lo x hx))
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  have hh : 11 ≤ Q.card := by
    have h16 : 4^2 ≤ 4^d := Nat.pow_le_pow_right (by decide) hd
    omega
  obtain ⟨S,sub,hc,hf,omitPair⟩ := avoid_edge (augmented_ok ins hh) hw (by omega) (by omega) ha ne
  refine ⟨S,sub,by omega,?_,four_pairs ins lo hi ha hb sub omitPair ?_⟩
  · exact fun x hx y hy e => hf x hx y hy (mem_union_left _ e)
  · intro x hx y hy ne
    by_contra! bad
    exact ne.symm (hf x hx y hy (mem_union_right _ (mem_filter.mpr ⟨sub hy,Or.inl bad⟩)))

theorem four_upper :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → d₀ ≤ d →
    K*4^d ≤ Q.card → (d-1)*(D+2) < Q.card → Goal Q N 3 d := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=3) (by decide) 0
  refine ⟨K,max t 2,hK,?_⟩
  intro Q N D d ins hd hm hw
  have hm' : 4^d ≤ Q.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add] at hw; omega
  exact (h Q N D d ins ((le_max_left _ _).trans hd) hm
    (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
      (four_binary ins ((le_max_right _ _).trans hd) hm' hw)
theorem four_even_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d t : ℕ, d₀ ≤ d → K*4^d ≤ (d-1)*(2*t+2)+1 →
      ∀ m : ℕ, Threshold 3 d (2*t) m ↔ (d-1)*(2*t+2) < m := by
  obtain ⟨K,n,hK,h⟩ := four_upper
  refine ⟨K,max n 2,hK,?_⟩
  intro d t hd he m
  constructor
  · intro ht
    have e : d-1+1 = d := by omega
    exact Ratio.ratio_lower (t:=t) (B:=3) (by omega) (by decide) (by rw [e];exact ht)
  · intro lt Q N ins hm
    exact h Q N (2*t) d ins ((le_max_left _ _).trans hd) (by omega) (by omega)
#print axioms four_upper
#print axioms four_even_exact
end
end GN53.Full

end AuditFour

section AuditOddPick

open Finset
namespace GN53.Full
noncomputable section
set_option maxHeartbeats 2100000
variable {Q : Finset ℝ} {N : ℝ → Finset ℝ} {D : ℕ}

lemma match_even (ins : Instance Q N D) (hm : 11 ≤ Q.card) (S : Finset ℝ)
    (hs : S ⊆ Q) (full : ∀ x ∈ S, ∃ y ∈ S, y ∈ ratioSet Q x) :
    ∃ k : ℕ, S.card = 2*k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases he : S = ∅
    · exact ⟨0,by simp [he]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    obtain ⟨y,hy,hxy⟩ := full x hx
    have hyx : x ∈ ratioSet Q y := mem_filter.mpr ⟨hs hx,(mem_filter.mp hxy).2.symm⟩
    have ne : x ≠ y := by
      obtain ⟨X,hX,band⟩ := ins.band
      intro e
      have h := (mem_filter.mp hxy).2
      simp only [e,or_self,abs_lt] at h
      linarith [(band y (hs hy)).1]
    let T := (S.erase x).erase y
    have ts : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have sz : T.card = S.card-1-1 := by
      unfold T
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,hy⟩),card_erase_of_mem hx]
    have htwo : 2 ≤ S.card := by
      have hh := card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
      rwa [card_pair ne] at hh
    have st : T ⊂ S := ⟨ts,fun h => by have := card_le_card h;omega⟩
    obtain ⟨k,hk⟩ := ih T st (ts.trans hs) (by
      intro z hz
      obtain ⟨nzy,hz'⟩ := mem_erase.mp hz
      obtain ⟨nzx,hzs⟩ := mem_erase.mp hz'
      obtain ⟨w,hw,hwz⟩ := full z hzs
      have hzw : z ∈ ratioSet Q w := mem_filter.mpr ⟨hs hzs,(mem_filter.mp hwz).2.symm⟩
      refine ⟨w,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hw⟩⟩,hwz⟩
      · intro e
        rw [e] at hzw
        exact nzx (card_le_one.mp (match_ratio ins hm y) z hzw x hyx)
      · intro e
        rw [e] at hzw
        exact nzy (card_le_one.mp (match_ratio ins hm x) z hzw y hxy))
    exact ⟨k+1,by omega⟩

lemma odd_pick (ins : Instance Q N D) (hm : 11 ≤ Q.card) (t : ℕ) (ht : D = 2*t+1)
    (d : ℕ) (S : Finset ℝ) (hs : S ⊆ Q) (hw : d = 0 ∨ (d-1)*(D+1) < S.card) :
    ∃ T ⊆ S, T.card = d ∧ Free (augmented Q N) T := by
  induction d generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp [Free]⟩
  | succ d ih =>
    have size : d*(D+1) < S.card := by simpa using hw
    have ex : ∃ x ∈ S, d = 0 ∨ (d-1)*(D+1) < (S \ augmented Q N x).card := by
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.zero_le _ |>.trans_lt size)
      cases d with
      | zero => exact ⟨x,hx,Or.inl rfl⟩
      | succ j =>
        rw [Nat.succ_mul] at size
        simp only [Nat.add_sub_cancel]
        by_cases full : ∀ a ∈ S, ∃ y ∈ S, y ∈ ratioSet Q a
        · obtain ⟨k,hk⟩ := match_even ins hm S hs full
          have eq : j*(D+1) = 2*(j*(t+1)) := by rw [ht];ring
          have he := (augmented_ok ins hm).cap x (hs hx)
          have hh := card_le_card_sdiff_add_card (s:=S) (t:=augmented Q N x)
          exact ⟨x,hx,Or.inr (by omega)⟩
        · push Not at full
          obtain ⟨a,ha,no⟩ := full
          have sub : S \ N a ⊆ S \ augmented Q N a := by
            intro y hy
            obtain ⟨h1,h2⟩ := mem_sdiff.mp hy
            exact mem_sdiff.mpr ⟨h1,fun e => (mem_union.mp e).elim h2 (no y h1)⟩
          have hh := card_le_card_sdiff_add_card (s:=S) (t:=N a)
          have he := ins.cap a (hs ha)
          exact ⟨a,ha,Or.inr (lt_of_lt_of_le (by omega) (card_le_card sub))⟩
    obtain ⟨x,hx,hg⟩ := ex
    obtain ⟨T,hT,hc,hf⟩ := ih _ (sdiff_subset.trans hs) hg
    have skip : ∀ y ∈ T, y ∉ augmented Q N x := fun y hy => (mem_sdiff.mp (hT hy)).2
    have sub := hT.trans sdiff_subset
    have hi := augmented_ok ins hm
    exact ⟨insert x T,insert_subset hx sub,
      by rw [card_insert_of_notMem (fun h => skip x h (hi.self x (hs hx))),hc],
      push_free hi (hs hx) (sub.trans hs) skip hf⟩

lemma four_odd_binary {Q N D d} (ins : Instance Q N D) (t : ℕ) (ht : D = 2*t+1) (hd : 2 ≤ d)
    (hm : 4^d ≤ Q.card) (hw : (d-1)*(D+1)+1 < Q.card) : Binary Q N 3 d := by
  have pow : ∀ j : ℕ, 2*j < 4^j := by
    intro j
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hex := lt_of_lt_of_le (pow d) hm
  have hq : Q.Nonempty := card_pos.mp (by omega)
  let a := Q.min' hq
  let b := Q.max' hq
  have ha : a ∈ Q := min'_mem Q hq
  have hb : b ∈ Q := max'_mem Q hq
  have lo : ∀ x ∈ Q, a ≤ x := fun x hx => min'_le Q x hx
  have hi : ∀ x ∈ Q, x ≤ b := fun x hx => le_max' Q x hx
  have ne : a ≠ b := by
    intro he
    have hs : Q ⊆ {a} := fun x hx => mem_singleton.mpr
      (le_antisymm ((hi x hx).trans he.ge) (lo x hx))
    have hc := card_le_card hs
    rw [card_singleton] at hc
    omega
  have hh : 11 ≤ Q.card := by
    have h16 : 4^2 ≤ 4^d := Nat.pow_le_pow_right (by decide) hd
    omega
  obtain ⟨S,hts,hc,hf⟩ := odd_pick ins hh t ht d (Q.erase a) (erase_subset _ _) (by
    right
    rw [card_erase_of_mem ha]
    omega)
  have sub := hts.trans (erase_subset _ _)
  have omitPair : a ∉ S ∨ b ∉ S := Or.inl (fun h => notMem_erase _ _ (hts h))
  refine ⟨S,sub,by omega,?_,four_pairs ins lo hi ha hb sub omitPair ?_⟩
  · exact fun x hx y hy e => hf x hx y hy (mem_union_left _ e)
  · intro x hx y hy ne
    by_contra! bad
    exact ne.symm (hf x hx y hy (mem_union_right _ (mem_filter.mpr ⟨sub hy,Or.inl bad⟩)))

theorem four_odd_upper :
    ∃ K d₀ : ℕ, 1 ≤ K ∧
    ∀ (Q : Finset ℝ) (N : ℝ → Finset ℝ) (D d : ℕ), Instance Q N D → Odd D → d₀ ≤ d →
    K*4^d ≤ Q.card → (d-1)*(D+1)+1 < Q.card → Goal Q N 3 d := by
  obtain ⟨K,t,hK,h⟩ := fullReduction (B:=3) (by decide) 0
  refine ⟨K,max t 2,hK,?_⟩
  intro Q N D d ins ho hd hm hw
  obtain ⟨j,hj⟩ := ho
  have hm' : 4^d ≤ Q.card := (Nat.le_mul_of_pos_left _ hK).trans hm
  have hle : (d-1)*D ≤ Q.card := by rw [Nat.mul_add] at hw; omega
  exact (h Q N D d ins ((le_max_left _ _).trans hd) hm
    (by simpa using Nat.mul_le_mul_left (d^2) hle)).mpr
      (four_odd_binary ins j hj ((le_max_right _ _).trans hd) hm' hw)

#print axioms odd_pick
#print axioms four_odd_upper
end
end GN53.Full

end AuditOddPick

section AuditOddBound

namespace GN53.Full.Ratio
open Finset
noncomputable section
set_option maxHeartbeats 2600000

lemma no_double {B : ℕ} (hB : 3 ≤ B) {x y : ℝ} (ne : x ≠ y)
    (rel : 2*x = y) : ¬ Sep B {x,y} := by
  intro h
  let c := fun z : ℝ => if z=x then (2:ℤ) else -1
  have b : ∀ z ∈ ({x,y} : Finset ℝ), |c z| ≤ (B:ℤ) := by
    intro z _
    unfold c
    split <;> norm_num <;> omega
  have w := h c b ⟨x,by simp,by simp [c]⟩
  rw [sum_insert (by simp [ne]),sum_singleton] at w
  norm_num [c,ne.symm,rel] at w

theorem odd_blocks (r t : ℕ) (hr : 0 < r) :
    ∃ (Q : Finset ℝ) (N : ℝ → Finset ℝ), Instance Q N (2*t+1) ∧
    Q.card = r*(2*t+2)+1 ∧ ∀ B : ℕ, 3 ≤ B → ¬ Goal Q N B (r+1) := by
  let : NeZero r := ⟨hr.ne'⟩
  let P := (univ : Finset (Idx r t)).image pt
  let key : ℝ → Idx r t := Function.invFun pt
  have left : ∀ i : Idx r t, key (pt i) = i := Function.leftInverse_invFun pt_inj
  have right : ∀ x ∈ P, pt (key x) = x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [left]
  let row := fun i : Idx r t =>
    (univ : Finset (Fin (t+1) × Bool)).image (fun j => (i.1,j))
  have row_mem (i j : Idx r t) : j ∈ row i ↔ j.1 = i.1 := by
    simp [row,Prod.ext_iff,eq_comm]
  let N := fun x : ℝ => ((row (key x)).erase (mate (key x))).image pt
  have edge (i j : Idx r t) : pt j ∈ N (pt i) ↔ j ≠ mate i ∧ j.1 = i.1 := by
    unfold N
    rw [left]
    constructor
    · intro h
      obtain ⟨u,hu,e⟩ := mem_image.mp h
      rw [← pt_inj e,← row_mem]
      exact mem_erase.mp hu
    · rintro ⟨hne,he⟩
      exact mem_image_of_mem pt (mem_erase.mpr ⟨hne,(row_mem _ _).mpr he⟩)
  have ins : Instance P N (2*t) := by
    constructor
    · refine ⟨8*(size r t:ℝ),?_,?_⟩
      · have hp : 1 ≤ (size r t:ℝ) := by
          exact_mod_cast (show 1 ≤ size r t by unfold size; exact Nat.mul_pos hr (by omega))
        linarith
      · intro x hx
        obtain ⟨i,_,rfl⟩ := mem_image.mp hx
        exact pt_band i
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact pt_gap i j
    · intro x _
      apply card_image_le.trans
      have hmem : mate (key x) ∈ row (key x) := (row_mem _ _).mpr rfl
      rw [card_erase_of_mem hmem]
      have hu : (row (key x)).card ≤ (t+1)*2 := by
        unfold row
        apply card_image_le.trans
        simp
      omega
    · intro x _
      exact image_mono pt (subset_univ _)
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (edge i i).mpr ⟨(mate_ne i).symm,rfl⟩
    · intro x hx y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [edge,edge]
      rintro ⟨hne,eq⟩
      refine ⟨?_,eq.symm⟩
      intro e
      apply hne
      rw [e]
      simp [mate]
  let u : Idx r t := (0,0,false)
  let X : ℝ := 8*(size r t:ℝ)
  let Y := 2*X
  have hp : 1 ≤ (size r t:ℝ) := by
    exact_mod_cast (show 1 ≤ size r t by unfold size; exact Nat.mul_pos hr (by omega))
  have hu : pt u = X := by
    simp [X,pt,val,num,u]
    ring
  have huP : X ∈ P := hu ▸ (show pt u ∈ P from mem_image_of_mem _ (mem_univ _))
  have hX : 2 ≤ X := by unfold X; linarith
  have limit : ∀ x ∈ P, X ≤ x ∧ x+1 ≤ Y := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    refine ⟨(pt_band i).1,?_⟩
    have ht := num_lt i
    unfold Y X pt
    exact_mod_cast (show val i+1 ≤ 2*(8*size r t) by unfold val;split <;> omega)
  have hY : Y ∉ P := fun h => by linarith [(limit Y h).2]
  let L := ((row u).erase u).image pt
  have Lsub : L ⊆ P := image_mono pt (subset_univ _)
  have Lcap : L.card ≤ 2*t+1 := by
    apply card_image_le.trans
    rw [card_erase_of_mem ((row_mem u u).mpr rfl)]
    have he : (row u).card ≤ (t+1)*2 := by
      unfold row
      apply card_image_le.trans
      simp
    omega
  let Q := insert Y P
  let A := fun x => if x=Y then insert Y L else if x ∈ L then insert Y (N x) else N x
  have notY (x) (hx : x ∈ P) : x ≠ Y := by rintro rfl; contradiction
  have Aold (x) (hx : x ∈ P) : A x = if x ∈ L then insert Y (N x) else N x := by
    simp only [A,ite_eq_right (notY x hx)]
  have AY : A Y = insert Y L := by simp [A]
  have old (x) (hx : x ∈ P) : N x ⊆ A x := by
    rw [Aold x hx]; split
    · exact subset_insert _ _
    · exact Subset.rfl
  have adj (x) (hx : x ∈ P) : Y ∈ A x ↔ x ∈ L := by
    have hn : Y ∉ N x := fun h => hY (ins.inside x hx h)
    rw [Aold x hx];split
    · rename_i hh; simp [hh]
    · rename_i hh; simp [hh,hn]
  have sub : P ⊆ Q := subset_insert _ _
  have fresh : Instance Q A (2*t+1) := by
    constructor
    · refine ⟨X,hX,?_⟩
      intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e];unfold Y;constructor <;> linarith
      · obtain ⟨h1,h2⟩ := limit x e
        exact ⟨h1,le_trans (by linarith : x ≤ Y) le_rfl⟩
    · intro x hx y hy ne
      rcases mem_insert.mp hx with e|e
      · rw [e] at ne ⊢
        have h := (limit y ((mem_insert.mp hy).resolve_left (Ne.symm ne))).2
        linarith [le_abs_self (Y-y)]
      rcases mem_insert.mp hy with h|h
      · rw [h];linarith [neg_le_abs (x-Y),(limit x e).2]
      exact ins.dist x e y h ne
    · intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e,AY]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right Lcap _)
      rw [Aold x e]
      have hn := ins.cap x e
      split
      · exact (card_insert_le _ _).trans (Nat.add_le_add_right hn _)
      · omega
    · intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e,AY];exact insert_subset (mem_insert_self _ _) (Lsub.trans sub)
      rw [Aold x e]
      split
      · exact insert_subset (mem_insert_self _ _) ((ins.inside x e).trans sub)
      · exact (ins.inside x e).trans sub
    · intro x hx
      rcases mem_insert.mp hx with e|e
      · rw [e,AY];simp
      exact old x e (ins.self x e)
    · intro x hx y hy h
      rcases mem_insert.mp hx with e|e <;> rcases mem_insert.mp hy with f|f
      · rw [e,f,AY];simp
      · rw [e] at h ⊢
        rw [AY]; exact mem_insert_of_mem ((adj y f).mp h)
      · rw [f,AY] at h
        rw [f];exact (adj x e).mpr ((mem_insert.mp h).resolve_left (notY x e))
      · apply old x e
        apply ins.sym x e y f
        rw [Aold y f] at h
        split at h
        · exact (mem_insert.mp h).resolve_left (notY x e)
        · exact h
  refine ⟨Q,A,fresh,?_,?_⟩
  · unfold Q
    rw [card_insert_of_notMem hY]
    unfold P
    rw [card_image_of_injective _ pt_inj]
    simp only [card_univ,Idx,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  · rintro B hb ⟨s,hs,hc,hf,sp⟩
    let tag := fun x => if x = Y then u.1 else (key x).1
    have missed (x) (hx : x ∈ P) (hxs : x ∈ s) (hys : Y ∈ s) (e : (key x).1 = u.1) : False := by
      by_cases eq : key x = u
      · have ex : x = X := (right x hx).symm.trans ((congrArg pt eq).trans hu)
        exact no_double hb (notY x hx) (by rw [ex])
          (hereditary sp (insert_subset hxs (singleton_subset_iff.mpr hys)))
      · have hL : x ∈ L := mem_image.mpr ⟨key x,mem_erase.mpr ⟨eq,(row_mem _ _).mpr e⟩,right x hx⟩
        exact (notY x hx) (hf Y hys x hxs (by rw [AY];exact mem_insert_of_mem hL))
    have inj : Set.InjOn tag (s : Set ℝ) := by
      intro x hx y hy eq
      rcases mem_insert.mp (hs hx) with ex|ex <;> rcases mem_insert.mp (hs hy) with ey|ey
      · exact ex.trans ey.symm
      · rw [ex] at hx
        simp only [tag,ex,ite_true,ite_eq_right (notY y ey)] at eq
        exact (missed y ey hy hx eq.symm).elim
      · rw [ey] at hy
        simp only [tag,ey,ite_true,ite_eq_right (notY x ex)] at eq
        exact (missed x ex hx hy eq).elim
      · simp only [tag,ite_eq_right (notY x ex),ite_eq_right (notY y ey)] at eq
        have piece : Sep B {x,y} := hereditary sp (insert_subset hx (singleton_subset_iff.mpr hy))
        by_cases em : key y = mate (key x)
        · have ey' : pt (mate (key x)) = y := by rw [← em,right y ey]
          have hm := bad_mate hb (key x)
          rw [ey',right x ex] at hm
          exact (hm piece).elim
        · have ad := (edge (key x) (key y)).mpr ⟨em,eq.symm⟩
          rw [right x ex,right y ey] at ad
          exact (hf x hx y hy (old x ex ad)).symm
    have count := card_le_univ (s.image tag)
    rw [card_image_iff.mpr inj,hc,Fintype.card_fin] at count
    omega

end
end GN53.Full.Ratio
namespace GN53.Full
theorem four_odd_exact :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ d t : ℕ, d₀ ≤ d → K*4^d ≤ (d-1)*(2*t+2)+2 →
      ∀ m : ℕ, Threshold 3 d (2*t+1) m ↔ (d-1)*(2*t+2)+1 < m := by
  obtain ⟨K,n,hK,h⟩ := four_odd_upper
  refine ⟨K,max n 2,hK,?_⟩
  intro d t hd he m
  constructor
  · intro ht
    obtain ⟨Q,N,ins,card,bad⟩ := Ratio.odd_blocks (d-1) t (by omega)
    rw [show d-1+1 = d by omega] at bad
    by_contra! le
    exact bad 3 (by decide) (ht Q N ins (le.trans card.ge))
  · intro lt Q N ins hm
    exact h Q N (2*t+1) d ins ⟨t,rfl⟩ ((le_max_left _ _).trans hd) (by omega) (lt_of_lt_of_le lt hm)
#print axioms Ratio.odd_blocks
#print axioms four_odd_exact
end GN53.Full

end AuditOddBound

section AuditExact234

namespace GN53.Full

/-- Claimed minimum pool size, for the three indicated bases in the range below. -/
def critical (b d D : ℕ) : ℕ :=
  if b = 4 then
    if Even D then (d-1)*(D+2)+1 else (d-1)*(D+1)+2
  else (d-1)*(D+1)+1

theorem exact234 :
    ∃ K d₀ : ℕ, 1 ≤ K ∧ ∀ b d D : ℕ, 2 ≤ b → b ≤ 4 → d₀ ≤ d →
      K*b^d ≤ critical b d D →
      ∀ m : ℕ, Threshold (b-1) d D m ↔ critical b d D ≤ m := by
  obtain ⟨K₂,n₂,h₂,f₂⟩ := binary_exact
  obtain ⟨K₃,n₃,h₃,f₃⟩ := ternary_exact
  obtain ⟨K₄,n₄,h₄,f₄⟩ := four_even_exact
  obtain ⟨K₅,n₅,h₅,f₅⟩ := four_odd_exact
  refine ⟨K₂+K₃+K₄+K₅,n₂+n₃+n₄+n₅,by omega,?_⟩
  intro b d D hl hu hd hk m
  interval_cases b
  · simp only [critical,show (2:ℕ) ≠ 4 by decide,ite_false] at hk ⊢
    exact f₂ d D (by omega) ((Nat.mul_le_mul_right _ (by omega : K₂ ≤ K₂+K₃+K₄+K₅)).trans hk) m
  · simp only [critical,show (3:ℕ) ≠ 4 by decide,ite_false] at hk ⊢
    exact f₃ d D (by omega) ((Nat.mul_le_mul_right _ (by omega : K₃ ≤ K₂+K₃+K₄+K₅)).trans hk) m
  · rcases Nat.even_or_odd D with he|ho
    · simp only [critical,ite_true,he] at hk ⊢
      obtain ⟨t,ht⟩ := he
      rw [show D = 2*t by omega] at hk ⊢
      exact f₄ d t (by omega) ((Nat.mul_le_mul_right _ (by omega : K₄ ≤ K₂+K₃+K₄+K₅)).trans hk) m
    · have he : ¬ Even D := Nat.not_even_iff_odd.mpr ho
      simp only [critical,ite_true,he,ite_false] at hk ⊢
      obtain ⟨t,ht⟩ := ho
      rw [ht] at hk ⊢
      exact f₅ d t (by omega) ((Nat.mul_le_mul_right _ (by omega : K₅ ≤ K₂+K₃+K₄+K₅)).trans hk) m

#print axioms exact234
end GN53.Full

end AuditExact234
