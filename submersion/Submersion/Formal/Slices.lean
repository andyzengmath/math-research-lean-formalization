module

public import Submersion.Formal.Taylor
public import Submersion.Formal.Parameters

/-!
# Base Taylor coefficients and joint smooth functions

The formal series at a parameter is the Taylor series of
the corresponding slice. Its coefficient functions are smooth
on the entire parameter space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

abbrev Base (d : ℕ) := SmoothGerm (𝓝 (0 : Coord d))
abbrev Joint (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  SmoothGerm (𝓝 (0 : Coord d × P))

def axis (i : Fin d) : Coord d := Pi.basisFun ℝ (Fin d) i

def horizontal (P : Type) [Zero P] (i : Fin d) : Coord d × P := (axis i, 0)

def base (d : ℕ) : Smooth (Coord d) →+* Series d := taylor axis 0

def joint (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Smooth (Coord d × P) →+* (P → Series d) :=
  RingHom.pi fun y ↦ taylor (horizontal P) (0,y)

theorem joint_coeff (F : Smooth (Coord d × P)) (m : Index d) (y : P) :
    coeff m (joint d P F y) = (jet (word (horizontal P) m) F).val (0,y) / factorial m :=
  rfl

theorem joint_regular (F : Smooth (Coord d × P)) (V : Set P) :
    Regular V (joint d P F) := by
  intro m
  simp only [joint_coeff]
  exact (((smooth _).comp (contDiff_const.prodMk contDiff_id)).contDiffOn).div_const _

theorem slice_D (F : Smooth (Coord d × P)) (y : P) (i : Fin d) :
    slice y (D (horizontal P i) F) = D (axis i) (slice y F) := by
  apply Subtype.ext
  funext x
  change _ = fderiv ℝ (F.val ∘ fun x ↦ (x,y)) x (axis i)
  rw [(((smooth F).differentiable (by simp) (x,y)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_left x y)).fderiv]
  rfl

theorem slice_jet (F : Smooth (Coord d × P)) (y : P) (l : List (Fin d)) :
    slice y (jet (l.map (horizontal P)) F) = jet (l.map axis) (slice y F) := by
  induction l generalizing F with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.map_cons, jet, jet, ih, slice_D]

theorem joint_slice (F : Smooth (Coord d × P)) (y : P) :
    joint d P F y = base d (slice y F) := by
  apply MvPowerSeries.ext
  intro m
  change (slice y (jet (m.toMultiset.toList.map (horizontal P)) F)).val 0 / factorial m = _
  rw [slice_jet]
  rfl

theorem joint_projection (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : Smooth (Coord d)) (y : P) : joint d P (projection _ P f) y = base d f := by
  rw [joint_slice]
  rfl

theorem base_near {f g : Smooth (Coord d)} (h : f.val =ᶠ[𝓝 0] g.val) :
    base d f = base d g := taylor_near axis 0 h

theorem joint_near {F G : Smooth (Coord d × P)} (h : F.val =ᶠ[𝓝 0] G.val) :
    joint d P F =ᶠ[𝓝 0] joint d P G := by
  obtain ⟨U, hu, V, hv, e⟩ := mem_nhds_prod_iff.mp h
  filter_upwards [hv] with y hy
  rw [joint_slice, joint_slice]
  apply base_near
  filter_upwards [hu] with x hx
  exact e (show (x,y) ∈ U ×ˢ V from ⟨hx,hy⟩)

end Submersion.Formal
