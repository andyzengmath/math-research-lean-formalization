import Hopf.CoeffAngles
import Hopf.CoeffAngularJet

/-!
# Angular profiles and the three entries of one bending mode
-/

noncomputable section

open scoped ContDiff
namespace Hopf.Ambient.Reduction.Auxiliary
open Surface Cheeger Deformation Slope

namespace AngularCalculation

/-- Both signed angular profiles satisfy the same rotation equations. -/
structure AxialPair where
  C : Param → ℝ
  S : Param → ℝ
  smoothC : ContDiffAt ℝ ∞ C 0
  smoothS : ContDiffAt ℝ ∞ S 0
  bound : ∀ y, |C y| ≤ 1
  unit : C 0 ^ 2 + S 0 ^ 2 = 1
  dC : ∀ i y, d i C y = 2*S y*i.2
  dS : ∀ i y, d i S y = -2*C y*i.2

def axisPair {z : Anchor} (hz : z ∈ anchors) : AxialPair := by
  have hp : ContDiffAt ℝ ∞ (fun q ↦ (anglePoint z q).1) 0 :=
    ((circle_smooth z).comp (f := splitPair) (by unfold splitPair; fun_prop)).contDiffAt
  exact {
    C := fun y ↦ cAxis (anglePoint z y)
    S := fun y ↦ sAxis (anglePoint z y)
    smoothC := smooth_dot hp.fst hp.snd
    smoothS := smooth_dot (smooth_cross (contDiffAt_const (c := z.2)) hp.fst) hp.snd
    bound := fun y ↦ cAxis_abs (anglePoint_mem hz y)
    unit := by simpa using sAxis_sq hz
    dC := fun i y ↦ (d_line (diff_cAxis z y) i).unique (angle_rates hz i y).1
    dS := fun i y ↦ (d_line (diff_sAxis z y) i).unique (angle_rates hz i y).2 }

namespace AxialPair

def opposite (a : AxialPair) : AxialPair where
  C := fun y ↦ -a.C y
  S := fun y ↦ -a.S y
  smoothC := a.smoothC.neg
  smoothS := a.smoothS.neg
  bound y := by simpa using a.bound y
  unit := by simpa using a.unit
  dC i y := by simp only [d, fderiv_fun_neg]
               change -(d i a.C y) = _
               rw [a.dC]; ring
  dS i y := by simp only [d, fderiv_fun_neg]
               change -(d i a.S y) = _
               rw [a.dS]; ring

def cosJet (a : AxialPair) (i j : Param) : Jet i j where
  f := a.C
  val := a.C 0
  di := 2*a.S 0*i.2
  dj := 2*a.S 0*j.2
  dij := -4*a.C 0*i.2*j.2
  smooth := a.smoothC
  value := rfl
  first := a.dC ..
  second := a.dC ..
  mixed := by
    have h : d j a.C = fun y ↦ (2*j.2) * a.S y := by funext y; rw [a.dC]; ring
    rw [h, d_scale (a.smoothS.differentiableAt (by simp)), a.dS]
    ring

def sinJet (a : AxialPair) (i j : Param) : Jet i j where
  f := a.S
  val := a.S 0
  di := -2*a.C 0*i.2
  dj := -2*a.C 0*j.2
  dij := -4*a.S 0*i.2*j.2
  smooth := a.smoothS
  value := rfl
  first := a.dS ..
  second := a.dS ..
  mixed := by
    have h : d j a.S = fun y ↦ (-2*j.2) * a.C y := by funext y; rw [a.dS]; ring
    rw [h, d_scale (a.smoothC.differentiableAt (by simp)), a.dC]
    ring

def plusWeight (a : AxialPair) (i j : Param) : Jet i j :=
  ((Jet.const 2).add (a.cosJet i j)).inv (by
    change 2 + a.C 0 ≠ 0
    linarith [(abs_le.mp (a.bound 0)).1])

def minusWeight (a : AxialPair) (i j : Param) : Jet i j :=
  ((Jet.const 2).add (Jet.scale (-1) (a.cosJet i j))).inv (by
    change 2 + (-1)*a.C 0 ≠ 0
    linarith [(abs_le.mp (a.bound 0)).2])

/-- Sum-sum entry, including the angular correction in its partial fraction form. -/
def uu (a : AxialPair) (A P X Y : ℝ) : Jet eV eV :=
  let c := a.cosJet eV eV
  let s := a.sinJet eV eV
  let w := a.minusWeight eV eV
  let beta := ((Jet.const 1).add (Jet.scale (-1) c)).mul w
  (Jet.scale (A^2/48) (c.add (Jet.scale (-1) w))).add
    ((Jet.scale (A/6) (beta.mul (Jet.linear P X))).add (Jet.scale (-A*Y/6) (s.mul w)))

/-- Sum-difference entry. The second height has sum slope Y and difference slope Q. -/
def uv (a : AxialPair) (A P Y Q : ℝ) : Jet eU eV :=
  let s := a.sinJet eU eV
  let u := a.plusWeight eU eV
  let w := a.minusWeight eU eV
  let alpha := ((s.mul s).mul u).mul w
  (Jet.scale (A/3) (alpha.mul (Jet.linear Y Q))).add
    ((Jet.scale (A*P/4) (s.mul u)).add (Jet.scale (-A*Q/12) (s.mul w)))

/-- Difference-difference entry. Its second sum derivative vanishes. -/
def vv (a : AxialPair) (A P X : ℝ) : Jet eU eU :=
  let c := a.cosJet eU eU
  let s := a.sinJet eU eU
  let u := a.plusWeight eU eU
  let coeff := ((Jet.const 1).add (Jet.scale (-1) c)).mul u
  (Jet.scale (-A/2) (coeff.mul (Jet.linear P X))).add (Jet.scale (A*X/2) (s.mul u))

end AxialPair
end AngularCalculation
end Hopf.Ambient.Reduction.Auxiliary
