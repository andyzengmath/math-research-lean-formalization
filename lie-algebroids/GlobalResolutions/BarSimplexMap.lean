module

public import GlobalResolutions.BarOrderedCoordinates
public import GlobalResolutions.BarFaceSimplex

@[expose] public section

/-!
# Affine maps of ordered simplices

An arbitrary simplex operator acts on the consecutive vertex
differences. Its affine extension agrees with the fiber sums of
barycentric coordinates, including when vertices coincide.
-/

open CategoryTheory Set
open scoped ContDiff Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar

/-- A monotone vertex map from the q-simplex to the p-simplex. -/
abbrev SimplexMap (p q : ℕ) := (Δ[p] : SSet.{0}) _⦋q⦌

namespace SimplexMap

variable {p q r : ℕ} (σ : SimplexMap p q)

/-- The column at i is the displacement between images of consecutive vertices. -/
def linear : Times q →L[ℝ] Times p :=
  (Pi.basisFun ℝ (Fin q)).constrL fun i => vertex (σ i.succ) - vertex (σ i.castSucc)

theorem linear_basis (i : Fin q) :
    σ.linear ((Pi.basisFun ℝ (Fin q)) i) = vertex (σ i.succ) - vertex (σ i.castSucc) :=
  Module.Basis.constrL_basis _ _ _

/-- The affine extension to all ordered coordinates. -/
def map (x : Times q) : Times p := σ.linear x + vertex (σ 0)

theorem hasFDerivAt (x : Times q) : HasFDerivAt σ.map σ.linear x :=
  σ.linear.hasFDerivAt.add_const _

theorem contDiff : ContDiff ℝ ∞ σ.map := σ.linear.contDiff.add contDiff_const

@[simp] theorem map_vertex (j : Fin (q + 1)) : σ.map (vertex j) = vertex (σ j) := by
  induction j using Fin.induction with
  | zero =>
    have h : vertex (0 : Fin (q + 1)) = 0 := by funext i; simp [vertex]
    rw [map, h, map_zero, zero_add]
  | succ i ih =>
    have h := σ.linear_basis i
    rw [← vertex_step, map_sub] at h
    rw [map] at ih ⊢
    rw [← eq_sub_iff_add_eq] at ih
    rw [sub_eq_iff_eq_add.mp h, ih]
    abel

theorem linear_vertex_sub (i j : Fin (q + 1)) :
    σ.linear (vertex i - vertex j) = vertex (σ i) - vertex (σ j) := by
  rw [map_sub, ← σ.map_vertex, ← σ.map_vertex, map, map, add_sub_add_right_eq_sub]

/-- The map on real weights, allowing arbitrary total mass. -/
theorem ofWeights_baryLinear (w : Fin (q + 1) → ℝ) :
    ofWeights (Integration.baryLinear (SSet.stdSimplex.objEquiv σ) w) =
      σ.linear (ofWeights w) + (∑ j, w j) • vertex (σ 0) := by
  calc
    _ = ∑ i, w i • vertex (σ i) := by
      rw [ofWeights, ← Finset.sum_fiberwise Finset.univ σ (fun i => w i • vertex (σ i))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Integration.baryLinear_apply, Finset.sum_smul]
      exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    _ = _ := by
      rw [ofWeights, map_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← σ.map_vertex i, map, smul_add, map_smul]

theorem linear_tangent (w : Fin (q + 1) → ℝ) (hw : ∑ i, w i = 0) :
    σ.linear (ofWeights w) =
      ofWeights (Integration.baryLinear (SSet.stdSimplex.objEquiv σ) w) := by
  rw [ofWeights_baryLinear, hw, zero_smul, add_zero]

theorem orderedEquiv_bary (t : Integration.Points ⦋q⦌) :
    (orderedEquiv p (Integration.bary (SSet.stdSimplex.objEquiv σ) t)).val =
      σ.map (orderedEquiv q t) := by
  change ofWeights (Integration.bary _ t).weights = σ.map (ofWeights t.weights)
  rw [← Integration.bary_restrict, ofWeights_baryLinear, t.total_of_fintype, one_smul, map]

theorem mapsTo_ordered : MapsTo σ.map (ordered q) (ordered p) := by
  intro x hx
  obtain ⟨t, ht⟩ := (orderedEquiv q).surjective ⟨x, hx⟩
  rw [← show (orderedEquiv q t).val = x from congrArg Subtype.val ht, ← σ.orderedEquiv_bary]
  exact Subtype.property _

/-- Composition on the actual standard simplices, in order of application τ then σ. -/
def comp (τ : SimplexMap q r) : SimplexMap p r :=
  (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv σ)).app _ τ

@[simp] theorem comp_apply (τ : SimplexMap q r) (i : Fin (r + 1)) :
    (σ.comp τ) i = σ (τ i) := rfl

theorem linear_comp (τ : SimplexMap q r) :
    (σ.comp τ).linear = σ.linear.comp τ.linear := by
  apply ContinuousLinearMap.coe_injective
  apply (Pi.basisFun ℝ (Fin r)).ext
  intro i
  change (σ.comp τ).linear _ = σ.linear (τ.linear _)
  rw [linear_basis, linear_basis, linear_vertex_sub]
  rfl

theorem map_comp (τ : SimplexMap q r) (x : Times r) :
    (σ.comp τ).map x = σ.map (τ.map x) := by
  rw [map, map, map, linear_comp, ContinuousLinearMap.comp_apply, map_add, add_assoc]
  exact congrArg (σ.linear (τ.linear x) + ·) (σ.map_vertex (τ 0)).symm

end SimplexMap

end GlobalResolutions.Kernel.Bar
