import Hopf.NormalEntries

/-!
# Affine normal graphs and their plane coordinates
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def combine (a b : F) : Param →L[ℝ] F :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b

theorem combine_apply (a b : F) (s : Param) : combine a b s = s.1 • a + s.2 • b := rfl

@[simp] theorem combine_u (a b : F) : combine a b eU = a := by simp [combine_apply, eU]
@[simp] theorem combine_v (a b : F) : combine a b eV = b := by simp [combine_apply, eV]

def incline (v : Motion) : Param →L[ℝ] Param := combine v.2.1 v.2.2

def affine (x : Param) (v : Motion) (y : Param) : Param := v.1 + incline v (y - x)

def point (x : Param) (v : Motion) : Space := hor x + ver v.1

def side (v : Motion) (i : Param) : Space := hor i + ver (incline v i)

def graph (x : Param) (v : Motion) (y : Param) : Space := hor y + ver (affine x v y)

@[simp] theorem affine_center (x : Param) (v : Motion) : affine x v x = v.1 := by
  simp [affine]

@[fun_prop] theorem smooth_affine (x : Param) (v : Motion) :
    ContDiff ℝ ∞ (affine x v) := by unfold affine; fun_prop

theorem d_affine (x i : Param) (v : Motion) :
    d i (affine x v) = fun _ ↦ incline v i := by
  funext y
  have he := (incline v).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  exact DFunLike.congr_fun (he.const_add v.1).fderiv i

theorem jet_affine (x : Param) (v : Motion) : jet (affine x v) x = v := by
  simp [jet, d_affine, incline]

theorem J_affine (g : Param → Data) (x : Param) (v : Motion) :
    J g (affine x v) x = J₀ (g x) v := by
  simp only [J, columns, jacobi, d_affine, affine_center, J₀]
  simp [d, incline]

@[simp] theorem graph_center (x : Param) (v : Motion) : graph x v x = point x v := by
  simp [graph, point]

@[simp] theorem graph_zero (x y : Param) : graph x 0 y = hor y := by
  simp [graph, affine, incline, combine_apply]

@[simp] theorem point_zero (x : Param) : point x 0 = hor x := by simp [point]

@[simp] theorem side_zero (i : Param) : side 0 i = hor i := by
  simp [side, incline, combine_apply]

theorem side_combine (a b : Motion) (i s : Param) :
    side (combine a b s) i =
      hor i + combine (ver (incline a i)) (ver (incline b i)) s := by
  simp only [side, incline, combine_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
    Prod.smul_fst, smul_add, map_add, map_smul]
  module

theorem graph_combine (a b : Motion) (x y s : Param) :
    graph x (combine a b s) y =
      hor y + combine (ver (affine x a y)) (ver (affine x b y)) s := by
  simp only [graph, affine, incline, combine_apply, Prod.snd_add, Prod.smul_snd, Prod.fst_add,
    Prod.smul_fst, smul_add, map_add, map_smul]
  module

@[fun_prop] theorem smooth_graph (x : Param) (v : Motion) :
    ContDiff ℝ ∞ (graph x v) := by
  unfold graph
  exact hor.contDiff.add (ver.contDiff.comp (smooth_affine x v))

theorem d_graph (x i : Param) (v : Motion) :
    d i (graph x v) = fun _ ↦ side v i := by
  funext y
  have h := (ver.hasFDerivAt.comp y
    (((smooth_affine x v).contDiffAt.differentiableAt (by simp)).hasFDerivAt))
  refine (DFunLike.congr_fun (hor.hasFDerivAt.add h).fderiv i).trans ?_
  change hor i + ver (d i (affine x v) y) = _
  rw [d_affine]
  rfl

end Hopf.Ambient.Normal
