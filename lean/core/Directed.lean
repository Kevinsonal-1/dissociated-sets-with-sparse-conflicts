import Weighted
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
