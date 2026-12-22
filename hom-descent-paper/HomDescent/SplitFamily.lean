module

public import HomDescent.LinearCorner
public import Mathlib.Algebra.Module.Submodule.EqLocus

/-!
# Hom coordinates for a family of strict summands

Each pair of module splittings defines a projector on the ambient Hom
complex. Its fixed subspace carries the induced topology. The differential
preserves this subspace, and extracting the actual maps identifies every
grade with the corresponding Hom space of the summands.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {Obj : Type*}

/-- A choice of strict curved enlargement for each module. -/
structure SplitFamily (S : HomCoordinates Obj D) (I : Type*) where
  ambient : I → Obj
  Space : I → Type*
  [add : ∀ i, AddCommGroup (Space i)]
  [scalar : ∀ i, Module ℂ (Space i)]
  [topology : ∀ i, TopologicalSpace (Space i)]
  [topAdd : ∀ i, IsTopologicalAddGroup (Space i)]
  [topScalar : ∀ i, ContinuousConstSMul ℂ (Space i)]
  conn : ∀ i, Curved.Connection D (Space i)
  curved : ∀ i, (conn i).IsCurved
  split : ∀ i, Curved.ClosedRetract (conn i) (S.conn (ambient i))

attribute [instance] SplitFamily.add SplitFamily.scalar SplitFamily.topology
  SplitFamily.topAdd SplitFamily.topScalar

namespace SplitFamily

variable {S : HomCoordinates Obj D} {I : Type*} (H : SplitFamily S I) (i j : I)

/-- The degree-zero projector on one ambient module. -/
def idempotent : (S.conn (H.ambient i)).hom (S.conn (H.ambient i)) 0 :=
  ⟨(H.split i).incl.comp (H.split i).retr,
    (S.conn (H.ambient i)).hom_comp (H.conn i) (S.conn (H.ambient i))
      (H.split i).incl_mem (H.split i).retr_mem⟩

/-- Act on the two sides by the target and source projectors. -/
def project : S.E (H.ambient i) (H.ambient j) →ₗ[ℂ] S.E (H.ambient i) (H.ambient j) :=
  let src := HomCoordinates.LinearCorner.encode (H := S) (H.idempotent i)
  let tgt := HomCoordinates.LinearCorner.encode (H := S) (H.idempotent j)
  (S.comp (U := H.ambient i) (V := H.ambient j) (W := H.ambient j) tgt).comp
    ((S.comp (U := H.ambient i) (V := H.ambient i) (W := H.ambient j)).flip src)

theorem eval_project (f : S.E (H.ambient i) (H.ambient j)) :
    S.eval (H.ambient i) (H.ambient j) (H.project i j f) =
      (H.split i).insert (H.split j)
        ((H.split i).extract (H.split j) (S.eval (H.ambient i) (H.ambient j) f)) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [project, LinearMap.comp_apply, LinearMap.flip_apply, S.eval_comp,
    HomCoordinates.LinearCorner.eval_encoded, idempotent, ContinuousLinearMap.comp_apply,
    Curved.ClosedRetract.insert_apply, Curved.ClosedRetract.extract_apply]

theorem project_project (f : S.E (H.ambient i) (H.ambient j)) :
    H.project i j (H.project i j f) = H.project i j f := by
  apply S.faithful (H.ambient i) (H.ambient j)
  rw [H.eval_project, H.eval_project, (H.split i).extract_insert]

theorem project_mem {k : ℤ} {f : S.E (H.ambient i) (H.ambient j)}
    (hf : f ∈ (S.cochain (H.ambient i) (H.ambient j)).grade k) :
    H.project i j f ∈ (S.cochain (H.ambient i) (H.ambient j)).grade k := by
  apply S.eval_mem_iff.mp
  rw [H.eval_project]
  exact (H.split i).insert_mem (H.split j)
    ((H.split i).extract_mem (H.split j) (S.eval_mem_iff.mpr hf))

/-- Closedness of the splittings gives the chain identity on each grade.
The ambient spanning property extends it to the total cochains. -/
theorem project_chain : ∀ f : S.E (H.ambient i) (H.ambient j),
    (S.cochain (H.ambient i) (H.ambient j)).d (H.project i j f) =
      H.project i j ((S.cochain (H.ambient i) (H.ambient j)).d f) := by
  refine S.on_grades (U := H.ambient i) (V := H.ambient j) ?_ ?_ ?_
  · intro k f hf
    apply S.faithful (H.ambient i) (H.ambient j)
    rw [S.eval_d (H.project_mem i j hf), H.eval_project, H.eval_project, S.eval_d hf,
      (H.split i).homD_insert, (H.split i).homD_extract]
  · simp only [map_zero]
  · intro f g hf hg
    simp only [map_add, hf, hg]

def corner : Submodule ℂ (S.E (H.ambient i) (H.ambient j)) :=
  (H.project i j).eqLocus LinearMap.id

theorem fixed (x : H.corner i j) : H.project i j x.val = x.val := x.property

def projected : S.E (H.ambient i) (H.ambient j) →ₗ[ℂ] H.corner i j :=
  LinearMap.codRestrict (H.corner i j) (H.project i j) (H.project_project i j)

theorem projected_val (x : H.corner i j) : H.projected i j x.val = x :=
  Subtype.ext (H.fixed i j x)

theorem d_mem (f : S.E (H.ambient i) (H.ambient j)) (hf : f ∈ H.corner i j) :
    (S.cochain (H.ambient i) (H.ambient j)).d f ∈ H.corner i j := by
  have eq : H.project i j f = f := hf
  change H.project i j ((S.cochain (H.ambient i) (H.ambient j)).d f) =
    (S.cochain (H.ambient i) (H.ambient j)).d f
  rw [← H.project_chain, eq]

/-- Restrict the ambient differential and take the subspace topology. -/
def cochain : Cochain (H.corner i j) where
  grade k := ((S.cochain (H.ambient i) (H.ambient j)).grade k).comap (H.corner i j).subtype
  closed k := ((S.cochain (H.ambient i) (H.ambient j)).closed k).preimage
    (H.corner i j).subtypeL.continuous
  d := (S.cochain (H.ambient i) (H.ambient j)).d.restrict (H.d_mem i j)
  square x := Subtype.ext ((S.cochain (H.ambient i) (H.ambient j)).square x.val)
  d_grade k x hx := (S.cochain (H.ambient i) (H.ambient j)).d_grade k x.val hx

theorem spans : (⨆ k, (H.cochain i j).grade k) = ⊤ := by
  have h : ∀ f, H.projected i j f ∈ ⨆ k, (H.cochain i j).grade k := by
    refine S.on_grades (U := H.ambient i) (V := H.ambient j) ?_ ?_ ?_
    · intro k f hf
      have hk : H.projected i j f ∈ (H.cochain i j).grade k := H.project_mem i j hf
      exact le_iSup (H.cochain i j).grade k hk
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro f g hf hg
      rw [map_add]
      exact Submodule.add_mem _ hf hg
  apply top_le_iff.mp
  intro x _
  rw [← H.projected_val i j x]
  exact h _

/-- The actual operator on a pair of summands. -/
def eval : H.corner i j →ₗ[ℂ] (H.Space i →L[ℂ] H.Space j) :=
  ((H.split i).extract (H.split j)).toLinearMap.comp
    ((S.eval (H.ambient i) (H.ambient j)).comp (H.corner i j).subtype)

theorem eval_apply (x : H.corner i j) :
    H.eval i j x =
      (H.split i).extract (H.split j) (S.eval (H.ambient i) (H.ambient j) x.val) := rfl

theorem eval_insert (x : H.corner i j) :
    (H.split i).insert (H.split j) (H.eval i j x) =
      S.eval (H.ambient i) (H.ambient j) x.val := by
  rw [H.eval_apply, ← H.eval_project, H.fixed]

theorem eval_projected (f : S.E (H.ambient i) (H.ambient j)) :
    H.eval i j (H.projected i j f) =
      (H.split i).extract (H.split j) (S.eval (H.ambient i) (H.ambient j) f) := by
  change (H.split i).extract (H.split j)
    (S.eval (H.ambient i) (H.ambient j) (H.project i j f)) = _
  rw [H.eval_project, (H.split i).extract_insert]

theorem faithful : Function.Injective (H.eval i j) := by
  intro x y he
  apply Subtype.ext
  apply S.faithful (H.ambient i) (H.ambient j)
  rw [← H.eval_insert i j x, ← H.eval_insert i j y, he]

theorem grade_range (k : ℤ) :
    ((H.cochain i j).grade k).map (H.eval i j) = (H.conn i).hom (H.conn j) k := by
  apply Submodule.ext
  intro f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : x.val ∈ (S.cochain (H.ambient i) (H.ambient j)).grade k := hx
    exact (H.split i).extract_mem (H.split j) (S.eval_mem_iff.mpr h)
  · intro hf
    have h := (H.split i).insert_mem (H.split j) hf
    rw [← S.grade_range, Submodule.mem_map] at h
    obtain ⟨y, hy, eq⟩ := h
    refine ⟨H.projected i j y, H.project_mem i j hy, ?_⟩
    rw [H.eval_projected, eq, (H.split i).extract_insert]

theorem eval_d {k : ℤ} {x : H.corner i j} (hx : x ∈ (H.cochain i j).grade k) :
    H.eval i j ((H.cochain i j).d x) = (H.conn i).homD (H.conn j) k (H.eval i j x) := by
  have h : x.val ∈ (S.cochain (H.ambient i) (H.ambient j)).grade k := hx
  change (H.split i).extract (H.split j)
    (S.eval (H.ambient i) (H.ambient j) ((S.cochain (H.ambient i) (H.ambient j)).d x.val)) = _
  rw [S.eval_d h, H.eval_apply, (H.split i).homD_extract]

/-- Hom coordinates on the smaller modules, constructed from the ambient family. -/
def coordinates : HomCoordinates I D where
  Space := H.Space
  conn := H.conn
  curved := H.curved
  E i j := H.corner i j
  cochain := H.cochain
  spans := H.spans
  eval := H.eval
  faithful := H.faithful
  grade_range := H.grade_range
  eval_d := by
    intro i j k x hx
    exact H.eval_d i j (k := k) (x := x) hx

variable (hc : Continuous (H.project i j))

/-- Continuity of the ambient projector suffices for continuous extraction. -/
def retract :
    CochainRetract (H.coordinates.cochain i j) (S.cochain (H.ambient i) (H.ambient j)) where
  incl := (H.corner i j).subtypeL
  retr := (⟨H.project i j, hc⟩ :
    S.E (H.ambient i) (H.ambient j) →L[ℂ] S.E (H.ambient i) (H.ambient j)).codRestrict
      (H.corner i j) (H.project_project i j)
  incl_degree := by
    intro k x hx
    rw [add_zero]
    exact hx
  retr_degree := by
    intro k x hx
    rw [add_zero]
    exact H.project_mem i j hx
  incl_chain _ := rfl
  retr_chain x := Subtype.ext (H.project_chain i j x)
  split x := H.projected_val i j x

theorem eval_incl (x : H.corner i j) :
    S.eval (H.ambient i) (H.ambient j) ((H.retract i j hc).incl x) =
      (H.split i).insert (H.split j) (H.coordinates.eval i j x) :=
  (H.eval_insert i j x).symm

theorem eval_retr (f : S.E (H.ambient i) (H.ambient j)) :
    H.coordinates.eval i j ((H.retract i j hc).retr f) =
      (H.split i).extract (H.split j) (S.eval (H.ambient i) (H.ambient j) f) :=
  H.eval_projected i j f

end SplitFamily
end HomDescent
