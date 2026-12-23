import Hopf.CheegerMetric

/-!
# Intrinsic distance by piecewise speed bounds
-/

noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

/-- The real number r bounds speed on one differentiable piece, run on [0,1]. -/
def Piece (G : E → Form) (x y : E) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ c : ℝ → E, c 0 = x ∧ c 1 = y ∧ (∀ s, unitSphereProduct (c s)) ∧
    Differentiable ℝ c ∧ ∀ s ∈ Icc (0 : ℝ) 1, G (c s) (deriv c s) (deriv c s) ≤ r^2

/-- A finite concatenation. Subdivision permits a separate speed bound on each piece. -/
inductive Trip (G : E → Form) : E → E → ℝ → Prop
  | piece {x y r} : Piece G x y r → Trip G x y r
  | join {x y z r s} : Trip G x y r → Trip G y z s → Trip G x z (r+s)

def distance (G : E → Form) (x y : E) : ℝ := sInf {r | Trip G x y r}

def Joined (G : E → Form) : Prop :=
  ∀ x y : E, unitSphereProduct x → unitSphereProduct y → ∃ r, Trip G x y r

variable {G H : E → Form} {x y z : E} {r s : ℝ}

theorem Trip.nonneg (h : Trip G x y r) : 0 ≤ r := by
  induction h with
  | piece h => exact h.1
  | join _ _ ha hb => exact add_nonneg ha hb

theorem Trip.ends (h : Trip G x y r) : unitSphereProduct x ∧ unitSphereProduct y := by
  induction h with
  | piece h =>
    obtain ⟨_,c,rfl,rfl,hc,_⟩ := h
    exact ⟨hc 0,hc 1⟩
  | join _ _ ha hb => exact ⟨ha.1,hb.2⟩

theorem Trip.reverse (h : Trip G x y r) : Trip G y x r := by
  induction h with
  | piece h =>
    obtain ⟨hr,c,rfl,rfl,hc,hd,hg⟩ := h
    have du (s : ℝ) : HasDerivAt (fun t ↦ c (1-t)) (-deriv c (1-s)) s :=
      HasDerivAt.comp_const_sub _ _ (hd _).hasDerivAt
    refine .piece ⟨hr,fun s ↦ c (1-s),by simp,by simp,fun _ ↦ hc _,
      fun s ↦ (du s).differentiableAt,fun s hs ↦ ?_⟩
    rw [(du s).deriv,map_neg,map_neg]
    have dn (A : Covector) (u : E) : (-A) u = -A u := rfl
    rw [dn,neg_neg]
    exact hg _ ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
  | join _ _ ha hb => rw [add_comm]; exact .join hb ha

theorem Trip.distance_le (h : Trip G x y r) : distance G x y ≤ r :=
  csInf_le ⟨0,fun _ h ↦ Trip.nonneg h⟩ h

theorem distance_nonneg (G : E → Form) (x y : E) : 0 ≤ distance G x y :=
  Real.sInf_nonneg fun _ h ↦ Trip.nonneg h

theorem Joined.le_distance (h : Joined G) (hx : unitSphereProduct x)
    (hy : unitSphereProduct y) (hl : ∀ s, Trip G x y s → r ≤ s) : r ≤ distance G x y :=
  le_csInf (h _ _ hx hy) hl

theorem Joined.reverse (h : Joined G) (hx : unitSphereProduct x) (hy : unitSphereProduct y) :
    distance G x y = distance G y x :=
  le_antisymm (h.le_distance hy hx (fun _ k ↦ k.reverse.distance_le))
    (h.le_distance hx hy (fun _ k ↦ k.reverse.distance_le))

theorem Joined.triangle (h : Joined G) (hx : unitSphereProduct x)
    (hy : unitSphereProduct y) (hz : unitSphereProduct z) :
    distance G x z ≤ distance G x y + distance G y z := by
  rw [← sub_le_iff_le_add]
  apply h.le_distance hx hy
  intro r a
  rw [sub_le_comm]
  exact h.le_distance hy hz (fun _ b ↦ sub_le_iff_le_add'.mpr (a.join b).distance_le)

theorem Joined.compare (h : Joined G) {a : ℝ} (ha : 0 < a) (f : E → E)
    (hmap : ∀ x y r, Piece G x y r → Piece H (f x) (f y) (a*r))
    (hx : unitSphereProduct x) (hy : unitSphereProduct y) :
    distance H (f x) (f y) ≤ a * distance G x y := by
  rw [← div_le_iff₀' ha]
  apply h.le_distance hx hy
  intro r h
  have h' : Trip H (f x) (f y) (a*r) := by
    clear hx hy
    induction h with
    | piece h => exact .piece (hmap _ _ _ h)
    | join _ _ i j => rw [mul_add]; exact .join i j
  exact (div_le_iff₀' ha).mpr h'.distance_le

end Hopf.Ambient.Cheeger.Parametric.Comparison
