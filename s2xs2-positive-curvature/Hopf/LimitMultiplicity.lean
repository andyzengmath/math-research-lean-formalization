import Hopf.ProfilePlanes
import Hopf.InteriorAxis

/-! # Points supporting more than one flat plane at positive Cheeger time -/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

open Deformation
open Reduction (anchorPlane anchorPlane_iff anchorPlane_eq)

def Multiple (t : ℝ) (p : E) : Prop :=
  ∃ P Q : Plane, P.p = p ∧ Q.p = p ∧ P ≠ Q ∧ curvature t P = 0 ∧ curvature t Q = 0

def Diagonal (p : E) : Prop := p.1 = p.2 ∨ p.1 = -p.2

private theorem interior_of_not_diagonal {p : E} (hp : unitSphereProduct p) (hd : ¬ Diagonal p) :
    |dot p.1 p.2| < 1 := by
  obtain ⟨x,y⟩ := p
  change ¬ (x = y ∨ x = -y) at hd
  obtain ⟨hx,hy⟩ := hp
  have pos (v : Vec) (hv : v ≠ 0) : 0 < dot v v :=
    lt_of_le_of_ne (dot_self_nonneg v) (fun e ↦ hv ((dot_zero_iff v).mp e.symm))
  have hs := pos (x - y) (sub_ne_zero.mpr fun h ↦ hd (.inl h))
  have ha := pos (x + y) (fun h ↦ hd (.inr (eq_neg_of_add_eq_zero_left h)))
  change |dot x y| < 1
  apply abs_lt.mpr
  change dot x x = 1 at hx
  change dot y y = 1 at hy
  simp only [dot, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  constructor <;> nlinarith only [hs, ha, hx, hy]

private theorem unit_perpendicular {x : Vec} (hx : dot x x = 1) :
    ∃ m : Vec, dot m m = 1 ∧ dot m x = 0 := by
  have ha : dot (eA : Vec) eA = 1 := by norm_num [eA, dot]
  by_cases h : Diagonal (x, eA)
  · refine ⟨eB, by norm_num [eB, dot], ?_⟩
    rcases h with h | h <;> change x = _ at h <;> rw [h] <;> norm_num [eA, eB, dot]
  · have hp : unitSphereProduct (x, eA) := ⟨hx, ha⟩
    obtain ⟨m,hm⟩ := interior_anchor hp (interior_of_not_diagonal hp h)
    exact ⟨m, hm.2.1, hm.2.2.1⟩

private theorem flat_planes_at_diagonal {p : E} (hp : unitSphereProduct p) (hd : Diagonal p) :
    ∃ P Q : Plane, P.p = p ∧ Q.p = p ∧ P ≠ Q ∧ Flat P ∧ Flat Q := by
  obtain ⟨m, hm, hx⟩ := unit_perpendicular hp.1
  let n := cross m p.1
  have hn : dot n n = 1 := calc
    dot n n = dot m m * dot p.1 p.1 - (dot m p.1)^2 := by dsimp [n, dot, cross]; ring
    _ = 1 := by rw [hm, hp.1, hx]; norm_num
  have hnx : dot n p.1 = 0 := by dsimp [n, dot, cross]; ring
  have hmn : dot m n = 0 := by dsimp [n, dot, cross]; ring
  have both (v : Vec) (hv : dot v p.1 = 0) : aligned v p := by
    refine ⟨hv, ?_⟩
    rcases hd with h | h
    · rwa [← h]
    · rw [h] at hv
      simp [dot] at hv ⊢
      linarith
  let z : ↥anchors := ⟨(p,m), hp, hm, both m hx⟩
  let w : ↥anchors := ⟨(p,n), hp, hn, both n hnx⟩
  refine ⟨anchorPlane z, anchorPlane w, rfl, rfl, ?_,
    (anchorPlane_iff _).mpr ⟨z,rfl⟩, (anchorPlane_iff _).mpr ⟨w,rfl⟩⟩
  intro e
  rcases ((anchorPlane_eq z w).mp e).2 with he | he
  · change m = n at he
    rw [he, hn] at hmn
    exact one_ne_zero hmn
  · change m = -n at he
    have k : dot (-n) n = -dot n n := by simp [dot]; ring
    rw [he, k, hn] at hmn
    norm_num at hmn

private theorem interior_plane {p : E} {m : Vec} (hm : (p,m) ∈ anchors)
    (hc : |dot p.1 p.2| < 1) {B : Plane} (hb : B.p = p) (hf : Flat B) :
    B = plane (angularFrame (p,m) hm) := by
  obtain ⟨x,rfl⟩ := plane_surjective B
  change x.p = p at hb
  subst p
  obtain ⟨hu,hv⟩ := aligned_of_interior (x := x) (m := m) hm hc ((flat_iff x).mp hf)
  obtain ⟨a,b,c,d,e,f,k⟩ := angular_basis (x := x) (m := m) hm.2.1 hm.2.2 hu hv
  exact plane_eq_iff.mpr ⟨rfl,a,b,c,d,k,e,f⟩

theorem multiple_pos {t : ℝ} (ht : 0 < t) {p : E} (hp : unitSphereProduct p) :
    Multiple t p ↔ Diagonal p := by
  constructor
  · rintro ⟨P,Q,hP,hQ,hne,h₁,h₂⟩
    by_contra h
    have hc := interior_of_not_diagonal hp h
    obtain ⟨m,hm⟩ := interior_anchor hp hc
    exact hne ((interior_plane hm hc hP ((plane_zero_iff ht P).mp h₁)).trans
      (interior_plane hm hc hQ ((plane_zero_iff ht Q).mp h₂)).symm)
  · intro hd
    obtain ⟨P,Q,hP,hQ,hne,h₁,h₂⟩ := flat_planes_at_diagonal hp hd
    exact ⟨P,Q,hP,hQ,hne,(plane_zero_iff ht P).mpr h₁,(plane_zero_iff ht Q).mpr h₂⟩

end Hopf.Ambient.Cheeger.Parametric.Comparison
