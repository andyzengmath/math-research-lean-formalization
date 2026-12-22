module

public import HomDescent.Projective

/-!
# Projection of connection insertions

In Section 5.1 the two coefficient factors and their product are projected
to the same lower index. The fibers are fixed. Compatibility of multiplication
then gives the transition identities for the target and source operators.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Projective

universe w

variable {E F G E' F' G' C D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
  [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup G'] [NormedSpace ℂ G']
  [NormedAddCommGroup C] [NormedSpace ℂ C] [NormedAddCommGroup D] [NormedSpace ℂ D]
  (P : Projective.{_,_,w} E C) (Q : Projective.{_,_,w} F D) (R : Projective.{_,_,w} G D)
  (P' : Projective.{_,_,w} E' C) (Q' : Projective.{_,_,w} F' D) (R' : Projective.{_,_,w} G' D)
  (μ : E →L[ℂ] F →L[ℂ] G) (μ' : E' →L[ℂ] F' →L[ℂ] G')
  (p : E →L[ℂ] E') (q : F →L[ℂ] F') (r : G →L[ℂ] G')
  (hμ : ∀ x y, r (μ x y) = μ' (p x) (q y))

include hμ

/-- On a pure input only the second coefficient of the insertion still
lies in a completed tensor. Functoriality transfers the multiplication square. -/
theorem insert_tmul_compat (s : C →L[ℂ] Q.X) (x : E) (c : C) :
    R.map R' r (P.insert Q R μ s (P.tmul x c)) =
      P'.insert Q' R' μ' (Q.post Q' C q s) (P.map P' p (P.tmul x c)) := by
  have square : r.comp (μ x) = (μ' (p x)).comp q := ContinuousLinearMap.ext (hμ x)
  have tensorSquare : (R.map R' r).comp (Q.map R (μ x)) =
      (Q'.map R' (μ' (p x))).comp (Q.map Q' q) := by
    rw [← Q.map_comp R R', square, Q.map_comp Q' R']
  rw [P.insert_tmul, P.map_tmul, P'.insert_tmul]
  exact DFunLike.congr_fun tensorSquare (s c)

/-- The insertion identity on the completion follows from the dense span. -/
theorem insert_compat (s : C →L[ℂ] Q.X) :
    (R.map R' r).comp (P.insert Q R μ s) =
      (P'.insert Q' R' μ' (Q.post Q' C q s)).comp (P.map P' p) := by
  apply P.hom_ext
  exact P.insert_tmul_compat Q R P' Q' R' μ μ' p q r hμ s

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- Project the target generator component and the variable Hom block. -/
theorem target_compat (s : C →L[ℂ] Q.X) :
    (R.post R' B r).comp (P.target Q R μ B s) =
      (P'.target Q' R' μ' B (Q.post Q' C q s)).comp (P.post P' B p) := by
  ext f b
  exact DFunLike.congr_fun (P.insert_compat Q R P' Q' R' μ μ' p q r hμ s) (f b)

/-- Project the source generator component and the variable Hom block. -/
theorem source_compat (e : B →L[ℂ] P.X) :
    (R.post R' B r).comp (P.source Q R μ B e) =
      (P'.source Q' R' μ' B (P.post P' B p e)).comp (Q.post Q' C q) := by
  ext f b
  exact DFunLike.congr_fun (P.insert_compat Q R P' Q' R' μ μ' p q r hμ f) (e b)

end HomDescent.Projective
