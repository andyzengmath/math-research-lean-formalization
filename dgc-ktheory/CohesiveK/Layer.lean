module

public import CohesiveK.Truncation

/-!
# The successive quotients of the good truncation

The quotient of two consecutive truncations projects to the cohomology
of the top degree. The kernel is acyclic, and the projection commutes
with the full differential on the total right modules.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  {E : Bounded A} {n : ℤ}

theorem layer_zero_iff (x : E.cutSpace n) :
    (E.step n).range.mkQ x = 0 ↔ x.val ∈ E.cutSpace (n - 1) := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨by rintro ⟨y, rfl⟩; exact y.property,
    fun h ↦ ⟨⟨x.val, h⟩, Subtype.ext rfl⟩⟩

/-- A layer cycle with zero top component is zero. -/
theorem layer_cycle_zero (x : E.cutSpace n) (hx : E.M.δ x.val ∈ E.cutSpace (n - 1))
    (hz : E.M.proj n x.val = 0) : x.val ∈ E.cutSpace (n - 1) := by
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [E.M.δ_proj, sub_add_cancel, hx.2 n (by omega)]
  · rcases (show n ≤ i by omega).eq_or_lt with rfl | h
    · exact hz
    · exact x.property.2 i h

namespace Projection

variable {q : E.V →ₗ[k] (E.cohomology n).V} (h : E.Projection n q)

include h

theorem top {x : E.V} (hx : x ∈ E.cutSpace n) : q x = q (E.M.proj n x) := by
  have e : E.cutSpace n ≤ q.eqLocus (q.comp (E.M.proj n)) := by
    apply E.cut_le
    intro v hv
    rw [mem_eqLocus, LinearMap.comp_apply]
    rcases hv with hv | ⟨i, hi, hv⟩
    · rw [(E.M.projection n).map_id _ hv.1]
    · rw [h.lower i hi v hv, E.M.proj_on _ _ _ hv, ite_eq_right hi.ne, map_zero]
  exact e hx

theorem previous {x : E.V} (hx : x ∈ E.cutSpace (n - 1)) : q x = 0 := by
  rw [h.top (E.cutSpace_mono (show n - 1 ≤ n by omega) hx), hx.2 n (by omega), map_zero]

/-- Map of the actual quotient, sending a top cycle to its cohomology class. -/
def layerMap : (E.layer n).V →ₗ[k] (E.cohomology n).V :=
  (E.step n).range.liftQ (q.comp (E.cutSpace n).subtype) <| by
    rintro _ ⟨x, rfl⟩
    exact h.previous x.property

theorem layerMap_mk (x : E.cutSpace n) :
    h.layerMap ((E.step n).range.mkQ x) = q x.val := rfl

theorem lift_cycle (x : E.cutSpace n) (hx : q x.val = 0)
    (hd : E.M.δ x.val ∈ E.cutSpace (n - 1)) :
    ∃ y : E.cutSpace n, x.val - E.M.δ y.val ∈ E.cutSpace (n - 1) := by
  let z : E.M.cycles n := ⟨E.M.proj n x.val, (E.M.projection n).map_mem _, x.property.1⟩
  have hz : (E.boundaries n).mkQ z = 0 :=
    (h.cycle z).symm.trans ((h.top x.property).symm.trans hx)
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
  let y : E.cutSpace n :=
    ⟨_, E.cut_of_lower n (show n - 1 < n by omega) ((E.M.projection _).map_mem u)⟩
  have he : E.M.δ y.val = z.val := by
    change E.M.δ (E.M.proj (n - 1) u) = _
    rw [E.M.δ_proj, sub_add_cancel, show E.M.δ u = z.val from hu,
      (E.M.projection n).map_id _ z.property.1]
  refine ⟨y, layer_cycle_zero (n := n) ⟨_, sub_mem x.property (E.cut_δ n y.property)⟩ ?_ ?_⟩
  · change E.M.δ (x.val - E.M.δ y.val) ∈ _
    rwa [map_sub, E.M.δ_sq, sub_zero]
  · change E.M.proj n (x.val - E.M.δ y.val) = _
    rw [he, map_sub, (E.M.projection n).map_id _ z.property.1]
    exact sub_self _

variable [Fintype ι]

theorem cut_strict :
    Strict (E.truncation n) (stalk n (E.flatCohomology n)) (q.comp (E.cutSpace n).subtype) := by
  refine ⟨chain (C := E.cutComplex n) (D := E.cohomologyComplex n)
    (f := q.comp (E.cutSpace n).subtype) ?_ (fun x ↦ (h.boundary x.val).symm), ?_⟩
  · intro j x hx
    apply Cubic.Twist.mem_axis.mpr
    intro hj
    change q x.val = 0
    rw [h.top x.property, E.M.proj_on n j x.val hx, ite_eq_right hj, map_zero]
  · intro x
    have e : E.cutSpace n ≤ ((q.rTensor A.P).comp E.θ).eqLocus
        ((E.cohomologyForms n).comp q) :=
      E.cut_le n fun _ hx ↦ mem_eqLocus.mpr (h.positive hx)
    change E.cohomologyForms n (q ((E.cutSpace n).subtype x)) = _
    rw [rTensor_comp_apply, ← (E.truncation_strict n).positive]
    exact (mem_eqLocus.mp (e x.property)).symm

theorem layer_strict :
    Strict (E.layer n) (stalk n (E.flatCohomology n)) h.layerMap := by
  refine ⟨chain (C := (E.layer n).C) (D := E.cohomologyComplex n) (f := h.layerMap) ?_ ?_, ?_⟩
  · rintro i _ ⟨x, hx, rfl⟩
    exact h.cut_strict.chain.graded i x hx
  · intro y
    obtain ⟨x, rfl⟩ := (E.step n).range.mkQ_surjective y
    exact h.cut_strict.chain.δ x
  · intro y
    obtain ⟨x, rfl⟩ := (E.step n).range.mkQ_surjective y
    rw [quotientForms_mk, ← rTensor_comp_apply]
    exact h.cut_strict.positive x

theorem layer_quasiIso :
    QuasiIso (E.layer n) (stalk n (E.flatCohomology n)) h.layerMap := by
  constructor
  · rintro z hz ⟨w, hw⟩
    obtain ⟨x, rfl⟩ := (E.step n).range.mkQ_surjective z
    have hd := (layer_zero_iff (E := E) (n := n) ((E.truncation n).M.δ x)).mp hz
    obtain ⟨y, hy⟩ := h.lift_cycle x hw.symm hd
    refine ⟨(E.step n).range.mkQ y, Eq.symm ?_⟩
    change _ = (E.step n).range.mkQ ((E.truncation n).M.δ y)
    rw [← sub_eq_zero, ← map_sub]
    exact (layer_zero_iff _).mpr hy
  · intro z _
    obtain ⟨x, rfl⟩ := (E.boundaries n).mkQ_surjective z
    let y : E.cutSpace n := ⟨x.val, E.cut_of_cycle n x.property⟩
    refine ⟨(E.step n).range.mkQ y, ?_, 0, ?_⟩
    · apply (layer_zero_iff (E := E) (n := n) ((E.truncation n).M.δ y)).mpr
      change E.M.δ x.val ∈ E.cutSpace (n - 1)
      rw [mem_ker.mp x.property.2]
      exact zero_mem _
    · rw [map_zero, h.layerMap_mk, show q y.val = _ from h.cycle x, sub_self]

/-- The projection itself has an inverse up to right-linear homotopy. -/
theorem layer_inverse :
    HasInverse (E.layer n) (stalk n (E.flatCohomology n)) (extendMap A h.layerMap) :=
  h.layer_strict.closed.homotopy_iff.mpr h.layer_quasiIso

end Projection

variable [Fintype ι] (E n)

/-- Each layer represents the shifted flat connection on the top cohomology. -/
theorem layer_equiv : HomotopyEquiv (E.layer n) (stalk n (E.flatCohomology n)) := by
  obtain ⟨q, h⟩ := E.projection_exists n
  obtain ⟨g, hg, hl, hr⟩ := h.layer_inverse
  exact ⟨_, g, h.layer_strict.closed, hg, hl, hr⟩

/-- Proposition 4.3 at a point. The bounds apply to the nested coefficient
subspaces. Each consecutive inclusion is a strict map of cohesive modules,
and its quotient is identified on the total modules up to homotopy. -/
theorem truncation_filtration :
    Monotone E.cutSpace ∧ (∃ a b : ℤ, a ≤ b ∧ E.cutSpace a = ⊥ ∧ E.cutSpace b = ⊤) ∧
    ∀ i, Strict (E.truncation i) E (E.cutSpace i).subtype ∧
      ShortExact (E.truncation (i - 1)) (E.truncation i) (E.layer i) ∧
      HomotopyEquiv (E.layer i) (stalk i (E.flatCohomology i)) :=
  ⟨E.cutSpace_mono, E.cut_bounded, fun i ↦
    ⟨E.truncation_strict i, E.layer_exact i, E.layer_equiv i⟩⟩

end CohesiveK.Bounded
