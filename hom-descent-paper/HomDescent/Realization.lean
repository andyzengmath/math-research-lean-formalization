module

public import HomDescent.ModuleMaps
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Transport of composition to Hom coordinates

Faithful evaluation identifies the total coordinates with their range in
continuous operators. The homogeneous pieces span the coordinates, so the
composition and Leibniz rules on actual homogeneous maps determine the rules
needed for descent on the total complexes.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients K} {Obj : Type*}

/-- Curved modules and cochain coordinates, before choosing a composition law.
The image of each homogeneous piece is the full space of maps of that degree. -/
structure HomCoordinates (Obj : Type*) (D : Curved.Coefficients K) where
  Space : Obj → Type*
  [add : ∀ U, AddCommGroup (Space U)]
  [scalar : ∀ U, Module ℂ (Space U)]
  [topology : ∀ U, TopologicalSpace (Space U)]
  [topAdd : ∀ U, IsTopologicalAddGroup (Space U)]
  [topScalar : ∀ U, ContinuousConstSMul ℂ (Space U)]
  conn : ∀ U, Curved.Connection D (Space U)
  curved : ∀ U, (conn U).IsCurved
  E : Obj → Obj → Type*
  [homAdd : ∀ U V, AddCommGroup (E U V)]
  [homModule : ∀ U V, Module ℂ (E U V)]
  [homTopology : ∀ U V, TopologicalSpace (E U V)]
  cochain : ∀ U V, Cochain (E U V)
  spans : ∀ U V, (⨆ i, (cochain U V).grade i) = ⊤
  eval : ∀ U V, E U V →ₗ[ℂ] (Space U →L[ℂ] Space V)
  faithful : ∀ U V, Function.Injective (eval U V)
  grade_range : ∀ U V i,
    ((cochain U V).grade i).map (eval U V) = (conn U).hom (conn V) i
  eval_d : ∀ {U V i} {x : E U V}, x ∈ (cochain U V).grade i →
    eval U V ((cochain U V).d x) = (conn U).homD (conn V) i (eval U V x)

attribute [instance] HomCoordinates.add HomCoordinates.scalar HomCoordinates.topology
  HomCoordinates.topAdd HomCoordinates.topScalar HomCoordinates.homAdd
  HomCoordinates.homModule HomCoordinates.homTopology

namespace HomCoordinates

variable (H : HomCoordinates Obj D) {U V W : Obj}

theorem eval_mem_iff {i : ℤ} {x : H.E U V} :
    H.eval U V x ∈ (H.conn U).hom (H.conn V) i ↔ x ∈ (H.cochain U V).grade i := by
  rw [← H.grade_range, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← H.faithful U V he]
  · exact fun hx ↦ ⟨x, hx, rfl⟩

theorem hom_mem_range {i : ℤ} {f : H.Space U →L[ℂ] H.Space V}
    (hf : f ∈ (H.conn U).hom (H.conn V) i) : f ∈ LinearMap.range (H.eval U V) := by
  rw [← H.grade_range, Submodule.mem_map] at hf
  obtain ⟨x, _, hx⟩ := hf
  exact ⟨x, hx⟩

/-- An additive property of the coordinates follows from its homogeneous cases. -/
theorem on_grades {P : H.E U V → Prop}
    (piece : ∀ i x, x ∈ (H.cochain U V).grade i → P x) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y)) : ∀ x, P x := by
  intro x
  have hx : x ∈ ⨆ i, (H.cochain U V).grade i := by
    rw [H.spans]
    exact Submodule.mem_top
  exact Submodule.iSup_induction (H.cochain U V).grade (motive := P) hx piece zero add

/-- Closure of the range follows by applying the span argument in each variable. -/
theorem comp_mem_range (g : H.E V W) (f : H.E U V) :
    (H.eval V W g).comp (H.eval U V f) ∈ LinearMap.range (H.eval U W) := by
  revert g
  refine H.on_grades (U := V) (V := W) ?_ ?_ ?_
  · intro i g hg
    revert f
    refine H.on_grades (U := U) (V := V) ?_ ?_ ?_
    · intro k f hf
      exact H.hom_mem_range ((H.conn U).hom_comp (H.conn V) (H.conn W)
        (H.eval_mem_iff.mpr hg) (H.eval_mem_iff.mpr hf))
    · rw [map_zero, ContinuousLinearMap.comp_zero]
      exact Submodule.zero_mem _
    · intro x y hx hy
      rw [map_add, ContinuousLinearMap.comp_add]
      exact Submodule.add_mem _ hx hy
  · rw [map_zero, ContinuousLinearMap.zero_comp]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add, ContinuousLinearMap.add_comp]
    exact Submodule.add_mem _ hx hy

/-- Invert evaluation on its range. -/
def fromRange (f : LinearMap.range (H.eval U V)) : H.E U V :=
  (LinearEquiv.ofInjective (H.eval U V) (H.faithful U V)).symm f

theorem eval_fromRange (f : LinearMap.range (H.eval U V)) :
    H.eval U V (H.fromRange f) = f.val :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (H.eval U V) (H.faithful U V)).apply_symm_apply f)

def identity (U : Obj) : H.E U U :=
  H.fromRange (U := U) (V := U)
    ⟨ContinuousLinearMap.id ℂ (H.Space U), H.hom_mem_range (H.conn U).id_mem⟩

theorem eval_id (U : Obj) :
    H.eval U U (H.identity U) = ContinuousLinearMap.id ℂ (H.Space U) := by
  rw [identity, H.eval_fromRange]

theorem id_degree (U : Obj) : H.identity U ∈ (H.cochain U U).grade 0 := by
  apply H.eval_mem_iff.mp
  rw [H.eval_id]
  exact (H.conn U).id_mem

def compose (g : H.E V W) (f : H.E U V) : H.E U W :=
  H.fromRange (U := U) (V := W)
    ⟨(H.eval V W g).comp (H.eval U V f), H.comp_mem_range g f⟩

theorem eval_compose (g : H.E V W) (f : H.E U V) :
    H.eval U W (H.compose g f) = (H.eval V W g).comp (H.eval U V f) := by
  rw [compose, H.eval_fromRange]

/-- Bilinearity of composition in the transported coordinates. -/
def comp : H.E V W →ₗ[ℂ] H.E U V →ₗ[ℂ] H.E U W := by
  refine LinearMap.mk₂ ℂ (H.compose (U := U) (V := V) (W := W)) ?_ ?_ ?_ ?_
  · intro g g' f
    apply H.faithful U W
    simp only [H.eval_compose, map_add, ContinuousLinearMap.add_comp]
  · intro c g f
    apply H.faithful U W
    simp only [H.eval_compose, map_smul, ContinuousLinearMap.smul_comp]
  · intro g f f'
    apply H.faithful U W
    simp only [H.eval_compose, map_add, ContinuousLinearMap.comp_add]
  · intro c g f
    apply H.faithful U W
    simp only [H.eval_compose, map_smul, ContinuousLinearMap.comp_smul]

theorem eval_comp (g : H.E V W) (f : H.E U V) :
    H.eval U W (H.comp g f) = (H.eval V W g).comp (H.eval U V f) :=
  H.eval_compose g f

theorem comp_degree {i k : ℤ} {g : H.E V W} {f : H.E U V}
    (hg : g ∈ (H.cochain V W).grade i) (hf : f ∈ (H.cochain U V).grade k) :
    H.comp g f ∈ (H.cochain U W).grade (i + k) := by
  apply H.eval_mem_iff.mp
  rw [H.eval_comp]
  exact (H.conn U).hom_comp (H.conn V) (H.conn W) (H.eval_mem_iff.mpr hg) (H.eval_mem_iff.mpr hf)

/-- For a homogeneous outer map, the Leibniz rule holds on the full inner Hom space. -/
theorem d_comp {i : ℤ} {g : H.E V W} (hg : g ∈ (H.cochain V W).grade i) (f : H.E U V) :
    (H.cochain U W).d (H.comp g f) =
      H.comp ((H.cochain V W).d g) f + (-1 : ℂ) ^ i • H.comp g ((H.cochain U V).d f) := by
  revert f
  refine H.on_grades (U := U) (V := V) ?_ ?_ ?_
  · intro k f hf
    apply H.faithful U W
    rw [H.eval_d (H.comp_degree hg hf), H.eval_comp, map_add, map_smul,
      H.eval_comp, H.eval_comp, H.eval_d hg, H.eval_d hf]
    exact (H.conn U).homD_comp (H.conn V) (H.conn W) i k _ _
  · simp only [map_zero, smul_zero, zero_add]
  · intro x y hx hy
    simp only [map_add, smul_add, hx, hy]
    abel

/-- The dg laws are transported from actual continuous maps. -/
def family : DGFamily Obj where
  Hom := H.E
  cochain := H.cochain
  identity := H.identity
  comp := H.comp
  comp_id := by
    intro U V f
    apply H.faithful U V
    rw [H.eval_comp, H.eval_id, ContinuousLinearMap.comp_id]
  id_comp := by
    intro U V f
    apply H.faithful U V
    rw [H.eval_comp, H.eval_id, ContinuousLinearMap.id_comp]
  assoc := by
    intro U V W X h g f
    apply H.faithful U X
    simp only [H.eval_comp, ContinuousLinearMap.comp_assoc]
  id_degree := H.id_degree
  d_id := by
    intro U
    apply H.faithful U U
    rw [H.eval_d (H.id_degree U), H.eval_id, Curved.Connection.homD_id, map_zero]
  comp_degree hg hf := H.comp_degree hg hf
  d_comp_zero hg f := by simpa only [zpow_zero, one_smul] using H.d_comp hg f
  d_comp_negOne hg f := by
    simpa only [zpow_neg_one, inv_neg_one, neg_one_smul, sub_eq_add_neg] using H.d_comp hg f

/-- Evaluation of this family is a realization in the original curved modules. -/
def realization : HomRealization H.family D where
  Space := H.Space
  conn := H.conn
  curved := H.curved
  eval := H.eval
  eval_degree hx := H.eval_mem_iff.mpr hx
  eval_id := H.eval_id
  eval_comp g f := H.eval_comp g f
  eval_d hx := H.eval_d hx

theorem identifies : H.realization.Identifies := by
  intro U V i
  constructor
  · intro x y he
    apply Subtype.ext
    apply H.faithful U V
    exact congrArg Subtype.val he
  · intro f
    let op : H.Space U →L[ℂ] H.Space V := f.val
    have hf : op ∈ (H.conn U).hom (H.conn V) i := f.property
    rw [← H.grade_range, Submodule.mem_map] at hf
    obtain ⟨x, hx, he⟩ := hf
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩

end HomCoordinates
end HomDescent
