module

public import HomDescent.CochainChart
public import HomDescent.SplitFamily

/-!
# Balanced extension on strict Hom corners

Compatibility of the two splitting maps on projected module vectors gives
both naturality squares on total Hom. In the induced corner topology,
ambient continuity suffices for continuity of scalar extension.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A K : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients A} {D' : Curved.Coefficients K} {Obj : Type*} {I : Type*}
  {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'}

namespace BalancedFamily

variable (E : BalancedFamily S T) {U V U' V' : Obj}

/-- Transport the completed endpoint along the equality of ambient labels. -/
abbrev vectorAt (h : U' = U) : S.Space U →L[ℂ] T.Space U' := by
  subst U'
  exact (E.obj U).vector

abbrev changeAt (hu : U' = U) (hv : V' = V) : S.E U V →ₗ[ℂ] T.E U' V' := by
  subst U'
  subst V'
  exact E.change U V

theorem eval_changeAt (hu : U' = U) (hv : V' = V) (f : S.E U V) (x : S.Space U) :
    T.eval U' V' (E.changeAt hu hv f) (E.vectorAt hu x) = E.vectorAt hv (S.eval U V f x) := by
  subst U'
  subst V'
  exact E.eval_change f x

theorem extAt (hu : U' = U) {f g : T.E U' V}
    (eq : ∀ x, T.eval U' V f (E.vectorAt hu x) = T.eval U' V g (E.vectorAt hu x)) :
    f = g := by
  subst U'
  exact E.ext (U := U) (V := V) eq

end BalancedFamily

/-- The smooth and completed splittings agree on projected vectors. -/
structure MatchedSplits (H : SplitFamily S I) (J : SplitFamily T I)
    (E : BalancedFamily S T) (e : BalancedFamily H.coordinates J.coordinates) : Prop where
  ambient : ∀ i, J.ambient i = H.ambient i
  incl : ∀ i x, (J.split i).incl ((e.obj i).vector x) =
    E.vectorAt (ambient i) ((H.split i).incl x)
  retr : ∀ i z, (J.split i).retr (E.vectorAt (ambient i) z) =
    (e.obj i).vector ((H.split i).retr z)

namespace MatchedSplits

variable {H : SplitFamily S I} {J : SplitFamily T I} {E : BalancedFamily S T}
  {e : BalancedFamily H.coordinates J.coordinates} (M : MatchedSplits H J E e) (i j : I)

/-- Insertion commutes with extension on every cochain of the corner. -/
theorem change_incl (x : H.corner i j) :
    E.changeAt (M.ambient i) (M.ambient j) x.val = (e.change i j x : J.corner i j).val := by
  apply E.extAt (M.ambient i) (V := J.ambient j)
  intro z
  have h : J.eval i j (e.change i j x) ((e.obj i).vector ((H.split i).retr z)) =
      (e.obj j).vector (H.eval i j x ((H.split i).retr z)) :=
    e.eval_change (U := i) (V := j) x ((H.split i).retr z)
  rw [E.eval_changeAt, ← H.eval_insert i j x, ← J.eval_insert i j (e.change i j x),
    (H.split i).insert_apply, (J.split i).insert_apply, M.retr, h]
  exact (M.incl j _).symm

/-- Extraction commutes with extension on the entire ambient complex. -/
theorem change_retr (f : S.E (H.ambient i) (H.ambient j)) :
    e.change i j (H.projected i j f) =
      J.projected i j (E.changeAt (M.ambient i) (M.ambient j) f) := by
  apply e.ext (U := i) (V := j)
  intro x
  erw [e.eval_change]
  change (e.obj j).vector (H.eval i j (H.projected i j f) x) =
    J.eval i j (J.projected i j (E.changeAt (M.ambient i) (M.ambient j) f))
      ((e.obj i).vector x)
  erw [H.eval_projected, J.eval_projected, (H.split i).extract_apply, (J.split i).extract_apply,
    M.incl, E.eval_changeAt, M.retr]

theorem change_project (f : S.E (H.ambient i) (H.ambient j)) :
    E.changeAt (M.ambient i) (M.ambient j) (H.project i j f) =
      J.project i j (E.changeAt (M.ambient i) (M.ambient j) f) :=
  (M.change_incl i j (H.projected i j f)).trans
    (congrArg (fun x : J.corner i j ↦ x.val) (M.change_retr i j f))

theorem continuous (hc : Continuous (E.changeAt (M.ambient i) (M.ambient j))) :
    Continuous (e.change i j) := by
  change Continuous fun x : H.corner i j ↦ (e.change i j x : J.corner i j)
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  have h : Continuous fun x : H.corner i j ↦ E.changeAt (M.ambient i) (M.ambient j) x.val :=
    hc.comp continuous_subtypeVal
  simp_rw [M.change_incl i j] at h
  exact h

/-- The same shifted tower presents the balanced map on the two summands. -/
def presentation {b N ℓ : ℕ}
    (hs : Continuous (H.project i j)) (ht : Continuous (J.project i j))
    (hc : Continuous (E.changeAt (M.ambient i) (M.ambient j)))
    (P : Presentation b N ℓ (S.cochain (H.ambient i) (H.ambient j))
      (T.cochain (J.ambient i) (J.ambient j)) ⟨E.changeAt (M.ambient i) (M.ambient j), hc⟩) :
    Presentation b N ℓ (H.coordinates.cochain i j) (J.coordinates.cochain i j)
      ⟨e.change i j, M.continuous i j hc⟩ where
  coefficients := P.coefficients
  base := P.base
  topForm := P.topForm
  offset := P.offset
  level := P.level
  smoothers := P.smoothers
  hom := P.hom
  forms := P.forms
  bound := P.bound
  smooth := (H.retract i j hs).trans P.smooth
  completed := (J.retract i j ht).trans P.completed
  incl_natural x := (P.incl_natural (x : H.corner i j).val).trans
    (congrArg P.completed.incl (M.change_incl i j x))
  retr_natural x := (M.change_retr i j (P.smooth.retr x)).trans
    (congrArg (J.projected i j) (P.retr_natural x))

end MatchedSplits
end HomDescent
