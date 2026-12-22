module

public import GlobalResolutions.BarFaceSeries
public import GlobalResolutions.RawPrism

@[expose] public section

/-!
# Nested faces in the framed Taylor cochain

Adjacent vertex differences form the coordinate basis, so the restrictions
of tangent vectors and forms compose. The auxiliary extension by zero is
natural for injective face maps since they preserve and reflect strict
monotonicity. Vanishing of the kernel integral on a degenerate
parametrization would require a separate argument.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Face

variable {k p q r : ℕ} {E A : Type*} (e : Face p q) (g : Face q r)

/-- Select the vertices of g among the vertices of e. -/
def comp : Face p r := ⟨g.vertices.trans e.vertices⟩

@[simp] theorem comp_vertices (i : Fin (r + 1)) :
    (e.comp g).vertices i = e.vertices (g.vertices i) := rfl

private theorem vertex_step (j : Fin r) :
    vertex j.succ - vertex j.castSucc = (Pi.basisFun ℝ (Fin r)) j := by
  funext i
  simp only [vertex, Pi.sub_apply, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff,
    Pi.basisFun_apply, Pi.single_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le, h.ne]
  · simp
  · simp [h.not_ge, h.not_gt, h.ne']

private theorem linear_vertex_sub (i j : Fin (q + 1)) :
    e.linear (vertex i - vertex j) = vertex (e.vertices i) - vertex (e.vertices j) := by
  rw [map_sub, ← e.map_vertex, ← e.map_vertex, e.map_eq_linear_add, e.map_eq_linear_add,
    add_sub_add_right_eq_sub]

theorem linear_comp : (e.comp g).linear = e.linear.comp g.linear := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin r)).ext
  intro i
  rw [← vertex_step]
  change (e.comp g).linear _ = e.linear (g.linear _)
  rw [linear_vertex_sub, linear_vertex_sub, linear_vertex_sub]
  rfl

theorem map_comp (x : Times r) : (e.comp g).map x = e.map (g.map x) := by
  rw [(e.comp g).map_eq_linear_add, e.map_eq_linear_add, g.map_eq_linear_add, map_add,
    linear_comp, add_assoc, ← e.map_eq_linear_add, e.map_vertex]
  rfl

theorem pullForm_comp [NormedAddCommGroup A] [NormedSpace ℝ A] {a : ℕ}
    (f : Form E A p a) : (e.comp g).pullForm f = g.pullForm (e.pullForm f) := by
  funext y
  simp only [pullForm, map_comp, linear_comp]
  rfl

theorem pull_comp [NormedAddCommGroup A] [NormedSpace ℝ A] (f : Forms E A p) :
    (e.comp g).pull f = g.pull (e.pull f) := by
  funext a
  rw [pull, pullForm_comp]
  rfl

/-- The standard simplicial inclusion associated to the vertex embedding. -/
def inclusion : (Δ[q] : SSet.{0}) ⟶ Δ[p] :=
  SSet.stdSimplex.map (SimplexCategory.mkHom e.vertices.toOrderHom)

@[simp] theorem inclusion_apply (σ : (Δ[q] : SSet.{0}) _⦋r⦌) (i : Fin (r + 1)) :
    (e.inclusion.app _ σ) i = e.vertices (σ i) := rfl

theorem inclusion_comp : (e.comp g).inclusion = g.inclusion ≫ e.inclusion := rfl

theorem inclusion_simplex : e.inclusion.app _ g.simplex = (e.comp g).simplex := rfl

theorem strictMono_inclusion (σ : (Δ[q] : SSet.{0}) _⦋r⦌) :
    StrictMono (e.inclusion.app _ σ) ↔ StrictMono σ := by
  constructor
  · intro h i j hij
    exact e.vertices.lt_iff_lt.mp (h hij)
  · intro h
    exact e.vertices.strictMono.comp h

theorem onFaces_inclusion [Zero A] (v : ∀ {s : ℕ}, Face p s → A)
    (σ : (Δ[q] : SSet.{0}) _⦋r⦌) :
    (onFaces v).val r (e.inclusion.app _ σ) =
      (onFaces (fun g => v (e.comp g))).val r σ := by
  by_cases h : StrictMono σ
  · have he := (e.strictMono_inclusion σ).mpr h
    simp only [onFaces, dite_eq_left he, dite_eq_left h]
    rfl
  · have he := mt (e.strictMono_inclusion σ).mp h
    simp only [onFaces, dite_eq_right he, dite_eq_right h]

variable [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)

/-- Naturality of the framed cochain, also on the auxiliary zero values. -/
theorem faceSeries_inclusion (σ : (Δ[q] : SSet.{0}) _⦋r⦌) :
    (faceSeries m f x).val r (e.inclusion.app _ σ) =
      (faceSeries m (fun i => e.pull (f i)) x).val r σ := by
  simp only [faceSeries, onFaces_inclusion, pull_comp]

theorem pullback_faceSeries [GlobalResolutions.Raw.Coeff A] :
    GlobalResolutions.Raw.pullback A e.inclusion (faceSeries m f x) =
      faceSeries m (fun i => e.pull (f i)) x := by
  ext r σ
  exact e.faceSeries_inclusion m f x σ

end GlobalResolutions.Kernel.Bar.Face
