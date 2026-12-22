module

public import HomDescent.BalancedConnection
public import HomDescent.Naturality
public import HomDescent.Realization

/-!
# Hom maps induced by balanced scalar extension

At a fixed Banach level, first extend the homogeneous operators on the
balanced tensors. The graded pieces span total Hom, so the extension
equation determines a linear map on all coordinates. The inclusion square
in a split presentation then gives continuity.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K} {Obj : Type*}

/-- One graded coefficient map and an objectwise realization of balanced tensors. -/
structure BalancedFamily (S : HomCoordinates Obj D) (T : HomCoordinates Obj D')
    extends CoefficientProjection D D' where
  obj : ∀ U, GradedExtension coeff (S.conn U) (T.conn U)
  vector_chain : ∀ U x, (T.conn U).d ((obj U).vector x) = (obj U).vector ((S.conn U).d x)

namespace BalancedFamily

variable {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'}
  (E : BalancedFamily S T) {U V : Obj}

/-- The connection can be reconstructed from the underlying graded action. -/
def connectionData (U : Obj) :
    BalancedConnectionData E.toCoefficientProjection (S.conn U) (T.conn U).toRepresentation where
  toBalancedExtension := (E.obj U).toBalancedExtension
  grade := (E.obj U).grade

theorem connection_eq (U : Obj) : T.conn U = (E.connectionData U).connection :=
  (E.connectionData U).connection_unique (T.conn U) rfl (E.vector_chain U)

/-- At degree zero this is ordinary extension by the identity on the left factor. -/
def extend (U V : Obj) {n : ℤ} (f : (S.conn U).hom (S.conn V) n) :
    (T.conn U).hom (T.conn V) n :=
  (E.obj U).extend (E.obj V) E.grade f

theorem extend_vector {n : ℤ} (f : (S.conn U).hom (S.conn V) n) (x : S.Space U) :
    (E.extend U V f).val ((E.obj U).vector x) = (E.obj V).vector (f.val x) :=
  (E.obj U).extend_vector (E.obj V) E.grade f x

theorem exists_extension (f : S.E U V) :
    ∃ g : T.E U V, ∀ x, T.eval U V g ((E.obj U).vector x) =
      (E.obj V).vector (S.eval U V f x) := by
  revert f
  refine S.on_grades (U := U) (V := V) ?_ ?_ ?_
  · intro n f hf
    let u : (S.conn U).hom (S.conn V) n := ⟨S.eval U V f, S.eval_mem_iff.mpr hf⟩
    obtain ⟨g, hg⟩ := T.hom_mem_range (E.extend U V u).property
    refine ⟨g, fun x ↦ ?_⟩
    rw [hg]
    exact E.extend_vector u x
  · exact ⟨0, fun x ↦ by simp only [map_zero, zero_apply]⟩
  · rintro f g ⟨f', hf⟩ ⟨g', hg⟩
    exact ⟨f' + g', fun x ↦ by simp only [map_add, add_apply, hf, hg]⟩

theorem ext {g h : T.E U V} (eq : ∀ x, T.eval U V g ((E.obj U).vector x) =
    T.eval U V h ((E.obj U).vector x)) : g = h := by
  let _ : T2Space (T.Space V) := (E.obj V).model.hausdorff
  apply T.faithful U V
  have dense := (E.obj U).toBalancedExtension.dense E.dense
  exact ContinuousLinearMap.ext (congrFun (dense.equalizer
    (T.eval U V g).continuous (T.eval U V h).continuous (funext eq)))

/-- Total Hom projection, recovered from extension of homogeneous maps. -/
def change (U V : Obj) : S.E U V →ₗ[ℂ] T.E U V where
  toFun f := (E.exists_extension f).choose
  map_add' f g := by
    apply E.ext
    intro x
    rw [(E.exists_extension (f + g)).choose_spec]
    simp only [map_add, add_apply, (E.exists_extension f).choose_spec,
      (E.exists_extension g).choose_spec]
  map_smul' c f := by
    apply E.ext
    intro x
    rw [(E.exists_extension (c • f)).choose_spec, RingHom.id_apply]
    simp only [map_smul, smul_apply, (E.exists_extension f).choose_spec]

theorem eval_change (f : S.E U V) (x : S.Space U) :
    T.eval U V (E.change U V f) ((E.obj U).vector x) = (E.obj V).vector (S.eval U V f x) :=
  (E.exists_extension f).choose_spec x

/-- Evaluation of the total projection on a homogeneous cochain is precisely
the operator constructed by the balanced universal property. -/
theorem eval_homogeneous (n : ℤ) (f : S.E U V) (hf : f ∈ (S.cochain U V).grade n) :
    T.eval U V (E.change U V f) = (E.extend U V
      (n := n) ⟨S.eval U V f, S.eval_mem_iff.mpr hf⟩).val := by
  let u : (S.conn U).hom (S.conn V) n := ⟨S.eval U V f, S.eval_mem_iff.mpr hf⟩
  obtain ⟨g, hg⟩ := T.hom_mem_range (E.extend U V u).property
  have h : E.change U V f = g := by
    apply E.ext
    intro x
    rw [hg, E.eval_change]
    exact (E.extend_vector u x).symm
  rw [h]
  exact hg

/-- The scalar extension respects the Hom differential on all cochains. -/
theorem change_d (f : S.E U V) :
    (T.cochain U V).d (E.change U V f) = E.change U V ((S.cochain U V).d f) := by
  revert f
  refine S.on_grades (U := U) (V := V) ?_ ?_ ?_
  · intro n f hf
    have hg : E.change U V f ∈ (T.cochain U V).grade n := by
      apply T.eval_mem_iff.mp
      rw [E.eval_homogeneous n f hf]
      exact (E.extend U V (n := n) ⟨S.eval U V f, S.eval_mem_iff.mpr hf⟩).property
    apply E.ext
    intro x
    rw [T.eval_d hg, Curved.Connection.homD_apply, E.eval_change, E.vector_chain, E.vector_chain,
      E.eval_change, E.eval_change, S.eval_d hf, Curved.Connection.homD_apply, map_sub, map_smul]
  · simp only [map_zero]
  · intro f g hf hg
    simp only [map_add, hf, hg]

/-- The inclusion square can be checked degree by degree. Its retraction
identifies the total map with a composite of continuous maps. -/
theorem continuous_of_inclusion {W Z : Type*}
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    {C : Cochain W} {C' : Cochain Z}
    (smooth : CochainRetract (S.cochain U V) C) (level : CochainRetract (T.cochain U V) C')
    (q : W →L[ℂ] Z)
    (square : ∀ n f, f ∈ (S.cochain U V).grade n →
      q (smooth.incl f) = level.incl (E.change U V f)) :
    Continuous (E.change U V) := by
  have h : ∀ f, q (smooth.incl f) = level.incl (E.change U V f) := by
    apply S.on_grades (U := U) (V := V) square
    · simp only [map_zero]
    · intro f g hf hg
      simp only [map_add, hf, hg]
  have eq : ⇑(E.change U V) = ⇑(level.retr.comp (q.comp smooth.incl)) := by
    funext f
    simp only [ContinuousLinearMap.comp_apply, h, level.split]
  rw [eq]
  exact ContinuousLinearMap.continuous _

/-- Density on vectors and the equation on all Hom inputs are consequences
of scalar extension. Continuity concerns the chosen total Hom topologies. -/
def projection (hc : ∀ U V, Continuous (E.change U V)) :
    ModuleProjection S.realization T.realization where
  vector U := (E.obj U).vector
  dense U := (E.obj U).toBalancedExtension.dense E.dense
  hausdorff U := (E.obj U).model.hausdorff
  faithful := T.faithful
  proj U V := ⟨E.change U V, hc U V⟩
  eval_proj := E.eval_change

/-- Extension of a degree-zero operator acts only on the module factor. -/
theorem extend_zero (f : (S.conn U).hom (S.conn V) 0) (α : K) (x : S.Space U) :
    (E.extend U V f).val ((T.conn U).act α ((E.obj U).vector x)) =
      (T.conn V).act α ((E.obj V).vector (f.val x)) := by
  have h := (E.obj U).extend_tmul (E.obj V) E.grade f α x
  simpa only [extend, Curved.Coefficients.twist, ite_eq_left Even.zero,
    ContinuousLinearMap.id_apply] using h

/-- Corollary 2.4 in balanced tensor coordinates. The four comparison
presentations use the canonical Hom projections at a single absolute level.
Both class recoveries use the actual balanced extensions of the lifted maps. -/
theorem descent (hc : ∀ U V, Continuous (E.change U V)) {P R : Obj} {b N j : ℕ}
    (pr : Presentation b N j (S.cochain P R) (T.cochain P R) ((E.projection hc).proj P R))
    (rp : Presentation b N j (S.cochain R P) (T.cochain R P) ((E.projection hc).proj R P))
    (pp : Presentation b N j (S.cochain P P) (T.cochain P P) ((E.projection hc).proj P P))
    (rr : Presentation b N j (S.cochain R R) (T.cochain R R) ((E.projection hc).proj R R))
    (e : Curved.ModuleHomotopyEquiv (T.conn P) (T.conn R)) :
    ∃ l : Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R),
      Curved.Recovers (T.conn P) (T.conn R) e.f.val (E.extend P R l.f).val ∧
      Curved.Recovers (T.conn R) (T.conn P) e.g.val (E.extend R P l.g).val :=
  (E.projection hc).descent S.identifies T.identifies pr rp pp rr
    (fun X Y f ↦ (E.extend X Y f).val) (fun _ _ f ↦ E.extend_vector f) e

end BalancedFamily
end HomDescent
