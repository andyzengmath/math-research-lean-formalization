import Hopf.NormalOperators

/-!
# Metric coefficients in a chart adapted to the torus

The first pair records longitude and the second pair latitude.
All derivatives here are derivatives of the component matrix in this chart.
-/

noncomputable section
open Filter
open scoped ContDiff Topology

namespace Hopf.Ambient.Normal
open Surface

abbrev Space := Param × Param
abbrev Dual := Space →L[ℝ] ℝ
abbrev Metric := Space →L[ℝ] Dual
abbrev First := Space →L[ℝ] Metric
abbrev Tensor := Space → Metric

scoped instance metricGroup : NormedAddCommGroup Metric := inferInstance
scoped instance metricSpace : NormedSpace ℝ Metric := inferInstance
scoped instance firstGroup : NormedAddCommGroup First := inferInstance
scoped instance firstSpace : NormedSpace ℝ First := inferInstance

abbrev Second := Space →L[ℝ] First

def hor : Param →L[ℝ] Space := ContinuousLinearMap.inl ℝ Param Param
def ver : Param →L[ℝ] Space := ContinuousLinearMap.inr ℝ Param Param

def sym (M : Metric) : Prop := ∀ a b, M a b = M b a

/-- The first-kind Christoffel covector, linear in the metric derivative. -/
def lowered (i j : Space) : First →L[ℝ] Dual :=
  LinearMap.toContinuousLinearMap
    { toFun := fun C ↦ (2 : ℝ)⁻¹ • (C i j + C j i - (C.flip i).flip j)
      map_add' := by
        intro C D
        apply ContinuousLinearMap.ext
        intro v
        simp only [smul_apply, add_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
        ring
      map_smul' := by
        intro s C
        apply ContinuousLinearMap.ext
        intro v
        simp only [RingHom.id_apply, smul_apply, add_apply, sub_apply,
          ContinuousLinearMap.flip_apply, smul_eq_mul]
        ring }

theorem lowered_apply (C : First) (i j v : Space) :
    lowered i j C v = (C i j v + C j i v - C v i j) / 2 := by
  change (2 : ℝ)⁻¹ * (C i j v + C j i v - C v i j) = _
  ring

def block (M : Metric) : Block := ((M.comp ver).flip.comp ver).flip

def drift (C : First) (i : Space) : Metric :=
  (2 : ℝ)⁻¹ • (C i + C.flip i - (C.flip i).flip)

theorem drift_apply (C : First) (i a b : Space) :
    drift C i a b = lowered i a C b := rfl

def coeff (M : Tensor) (x : Param) : Data where
  B := block (M (hor x))
  U i := block (drift (fderiv ℝ M (hor x)) (hor i))
  A i j := block ((lowered (hor i) (hor j)).comp (fderiv ℝ (fderiv ℝ M) (hor x)))

theorem B_apply (M : Tensor) (x a b : Param) :
    (coeff M x).B a b = M (hor x) (ver a) (ver b) := rfl

theorem U_apply (M : Tensor) (x i a b : Param) :
    (coeff M x).U i a b = lowered (hor i) (ver a) (fderiv ℝ M (hor x)) (ver b) := rfl

theorem A_apply (M : Tensor) (x i j a b : Param) :
    (coeff M x).A i j a b =
      lowered (hor i) (hor j) (fderiv ℝ (fderiv ℝ M) (hor x) (ver a)) (ver b) := rfl

/-- The lowered metric variation acts on the normal test vector in the last slot. -/
def shape (P : Tensor) (x i j : Param) : Cov :=
  (lowered (hor i) (hor j) (fderiv ℝ P (hor x))).comp ver

def D (P : Tensor) (x : Param) : Columns := columns (shape P x)

def restriction (Q : Tensor) (i j x : Param) := Q (hor x) (hor i) (hor j)

def curlQ (Q : Tensor) : Param → ℝ :=
  angularCurl (restriction Q eU eU) (restriction Q eU eV) (restriction Q eV eV)

end Hopf.Ambient.Normal
