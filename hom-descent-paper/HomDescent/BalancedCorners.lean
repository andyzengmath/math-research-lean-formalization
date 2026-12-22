module

public import HomDescent.BalancedProjection
public import HomDescent.Summands

/-!
# Continuity and naturality of balanced Hom projections

For a free pair it suffices to measure operators on generators. For a
corner, first extend the two strict module splittings. Insertion and
extraction then commute with the algebraic Hom projection, so continuity
passes to the corner.
-/

@[expose] public section

noncomputable section
namespace HomDescent.BalancedFamily

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K} {Obj : Type*}
  {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'}
  (E : BalancedFamily S T) {U V U' V' : Obj}

section Generators

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] (g : B →L[ℂ] S.Space U)

/-- Project the values of a smooth operator on the generators at the chosen level. -/
def smoothReading (V : Obj) (f : S.E U V) : B →L[ℂ] (E.obj V).model.Y :=
  (E.obj V).model.equiv.toContinuousLinearMap.comp
    ((E.obj V).vector.comp ((S.eval U V f).comp g))

/-- Read a completed operator on the same generators. -/
def levelReading (V : Obj) (f : T.E U V) : B →L[ℂ] (E.obj V).model.Y :=
  (E.obj V).model.equiv.toContinuousLinearMap.comp
    ((T.eval U V f).comp ((E.obj U).vector.comp g))

theorem reading_change (f : S.E U V) :
    E.levelReading g V (E.change U V f) = E.smoothReading g V f := by
  apply ContinuousLinearMap.ext
  intro b
  simp only [levelReading, smoothReading, ContinuousLinearMap.comp_apply, E.eval_change]

/-- Continuity for the projected smooth seminorm and the completed generator topology. -/
theorem continuous_of_generators (smooth : Continuous (E.smoothReading g V))
    (level : Topology.IsInducing (E.levelReading g V)) : Continuous (E.change U V) := by
  apply level.continuous_iff.mpr
  have h : E.levelReading g V ∘ E.change U V = E.smoothReading g V :=
    funext (E.reading_change g)
  rw [h]
  exact smooth

end Generators

theorem operator_ext {f g : T.Space U →L[ℂ] T.Space V}
    (h : ∀ x, f ((E.obj U).vector x) = g ((E.obj U).vector x)) : f = g := by
  let _ : T2Space (T.Space V) := (E.obj V).model.hausdorff
  have dense := (E.obj U).toBalancedExtension.dense E.dense
  exact ContinuousLinearMap.ext (congrFun (dense.equalizer f.continuous g.continuous (funext h)))

theorem extend_act (f : (S.conn U).hom (S.conn V) 0) (α : K) (y : T.Space U) :
    (E.extend U V f).val ((T.conn U).act α y) = (T.conn V).act α ((E.extend U V f).val y) := by
  have h : (E.extend U V f).val.comp ((T.conn U).act α) =
      ((T.conn V).act α).comp (E.extend U V f).val := by
    apply E.operator_ext
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      E.extend_zero, E.extend_vector]
  exact DFunLike.congr_fun h y

theorem extend_chain (f : (S.conn U).hom (S.conn V) 0)
    (closed : ∀ x, (S.conn V).d (f.val x) = f.val ((S.conn U).d x)) (y : T.Space U) :
    (T.conn V).d ((E.extend U V f).val y) = (E.extend U V f).val ((T.conn U).d y) := by
  have h : (T.conn V).d.comp (E.extend U V f).val =
      (E.extend U V f).val.comp (T.conn U).d := by
    apply E.operator_ext
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, E.extend_vector,
      E.vector_chain, E.vector_chain, E.extend_vector, closed]
  exact DFunLike.congr_fun h y

section Split

variable (s : Curved.ClosedRetract (S.conn U) (S.conn U'))

/-- Scalar extension preserves a strict closed module retraction. -/
def closedRetract : Curved.ClosedRetract (T.conn U) (T.conn U') where
  incl := (E.extend U U' (n := 0) ⟨s.incl, s.incl_mem⟩).val
  retr := (E.extend U' U (n := 0) ⟨s.retr, s.retr_mem⟩).val
  incl_grade i x hx := by
    simpa only [add_zero] using
      (E.extend U U' (n := 0) ⟨s.incl, s.incl_mem⟩).property.1 i x hx
  retr_grade i x hx := by
    simpa only [add_zero] using
      (E.extend U' U (n := 0) ⟨s.retr, s.retr_mem⟩).property.1 i x hx
  incl_act := E.extend_act (U := U) (V := U') ⟨s.incl, s.incl_mem⟩
  retr_act := E.extend_act (U := U') (V := U) ⟨s.retr, s.retr_mem⟩
  incl_chain := E.extend_chain (U := U) (V := U') ⟨s.incl, s.incl_mem⟩ s.incl_chain
  retr_chain := E.extend_chain (U := U') (V := U) ⟨s.retr, s.retr_mem⟩ s.retr_chain
  split y := by
    have h : (E.extend U' U (n := 0) ⟨s.retr, s.retr_mem⟩).val.comp
        (E.extend U U' (n := 0) ⟨s.incl, s.incl_mem⟩).val =
        ContinuousLinearMap.id ℂ (T.Space U) := by
      apply E.operator_ext
      intro x
      simp only [ContinuousLinearMap.comp_apply, E.extend_vector, ContinuousLinearMap.id_apply]
      exact congrArg (E.obj U).vector (s.split x)
    exact DFunLike.congr_fun h y

theorem incl_vector (x : S.Space U) :
    (E.closedRetract s).incl ((E.obj U).vector x) = (E.obj U').vector (s.incl x) :=
  E.extend_vector (U := U) (V := U') (n := 0) ⟨s.incl, s.incl_mem⟩ x

theorem retr_vector (x : S.Space U') :
    (E.closedRetract s).retr ((E.obj U').vector x) = (E.obj U).vector (s.retr x) :=
  E.extend_vector (U := U') (V := U) (n := 0) ⟨s.retr, s.retr_mem⟩ x

end Split

variable (s : S.Summand U V U' V') (t : T.Summand U V U' V')
  (src : t.source = E.closedRetract s.source) (tgt : t.target = E.closedRetract s.target)

include src tgt

theorem change_incl (f : S.E U V) :
    E.change U' V' (s.incl f) = t.incl (E.change U V f) := by
  apply E.ext
  intro x
  rw [E.eval_change, s.eval_incl, t.eval_incl, src, tgt, Curved.ClosedRetract.insert_apply,
    Curved.ClosedRetract.insert_apply, E.retr_vector, E.eval_change, E.incl_vector]

theorem change_retr (f : S.E U' V') :
    E.change U V (s.retr f) = t.retr (E.change U' V' f) := by
  apply E.ext
  intro x
  rw [E.eval_change, s.eval_retr, t.eval_retr, src, tgt, Curved.ClosedRetract.extract_apply,
    Curved.ClosedRetract.extract_apply, E.incl_vector, E.eval_change, E.retr_vector]

/-- Continuity descends from an ambient pair using the induced corner topologies. -/
theorem continuous_of_summand (ambient : Continuous (E.change U' V')) :
    Continuous (E.change U V) :=
  E.continuous_of_inclusion s.retract t.retract ⟨E.change U' V', ambient⟩
    (fun _ f _ ↦ E.change_incl s t src tgt f)

end HomDescent.BalancedFamily
