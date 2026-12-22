module

public import HomDescent.Insertion

/-!
# Projection of signed generator terms

The target term uses the parity operator on the first coefficient.
The source term multiplies the coefficients in the reverse order.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Projective

universe uE uE' uF uG uA uC uD uX

variable {E : Type uE} {E' : Type uE'} {F : Type uF} {G : Type uG} {A : Type uA}
  {C : Type uC} {D : Type uD}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [NormedAddCommGroup C] [NormedSpace ℂ C]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

section Fiber

variable (P : Projective.{uE,uC,uX} E C) (Q : Projective.{uE,uD,uX} E D)

/-- Apply a bounded map to the fiber factor. -/
def right (g : C →L[ℂ] D) : P.X →L[ℂ] Q.X :=
  P.lift (Q.tmul.flip.comp g).flip

theorem right_tmul (g : C →L[ℂ] D) (x : E) (c : C) :
    P.right Q g (P.tmul x c) = Q.tmul x (g c) :=
  P.lift_tmul (Q.tmul.flip.comp g).flip x c

theorem right_compat (P' : Projective.{uE',uC,uX} E' C)
    (Q' : Projective.{uE',uD,uX} E' D) (g : C →L[ℂ] D) (p : E →L[ℂ] E') :
    (Q.map Q' p).comp (P.right Q g) = (P'.right Q' g).comp (P.map P' p) := by
  apply P.hom_ext
  intro x c
  simp only [ContinuousLinearMap.comp_apply, right_tmul, map_tmul]

end Fiber

/-- Project multiplication by a source coefficient on the left. -/
theorem source_project (Q : Projective.{uE,uD,uX} E D) (Z : Projective.{uG,uD,uX} G D)
    (T : Projective.{uA,uD,uX} A D)
    (e : E →L[ℂ] A) (θ : F →L[ℂ] A) (r : G →L[ℂ] A)
    (μ : F →L[ℂ] E →L[ℂ] G) (ν : A →L[ℂ] A →L[ℂ] A)
    (hμ : ∀ w x, r (μ w x) = ν (θ w) (e x)) (w : F) (y : Q.X) :
    Z.map T r (Q.map Z (μ w) y) = T.map T (ν (θ w)) (Q.map T e y) := by
  have square : r.comp (μ w) = (ν (θ w)).comp e := ContinuousLinearMap.ext (hμ w)
  have eq : (Z.map T r).comp (Q.map Z (μ w)) =
      (T.map T (ν (θ w))).comp (Q.map T e) := by
    rw [← Q.map_comp Z T, square, Q.map_comp T T]
  exact DFunLike.congr_fun eq y

/-- On the projected coefficient piece, parity acts by the scalar `σ`.
The resulting identity on pure tensors extends to the entire source. -/
theorem target_project (P : Projective.{uE,uC,uX} E C) (Q : Projective.{uE,uD,uX} E D)
    (W : Projective.{uF,uD,uX} F D) (Z : Projective.{uG,uD,uX} G D)
    (T : Projective.{uA,uD,uX} A D) (g : C →L[ℂ] D)
    (e : E →L[ℂ] A) (θ : F →L[ℂ] A) (r : G →L[ℂ] A)
    (μ : E →L[ℂ] F →L[ℂ] G) (ν : A →L[ℂ] A →L[ℂ] A)
    (τ : A →L[ℂ] A) (σ : ℂ) (hμ : ∀ x w, r (μ x w) = ν (e x) (θ w))
    (hτ : ∀ x, τ (e x) = σ • e x) (s : D →L[ℂ] W.X) (z : P.X) :
    σ • Z.map T r (P.insert W Z μ (s.comp g) z) =
      T.insert T T (ν.comp τ) ((W.map T θ).comp s) (Q.map T e (P.right Q g z)) := by
  have scale (f : A →L[ℂ] A) (y : T.X) : T.map T (σ • f) y = σ • T.map T f y := by
    unfold map
    rw [map_smul, smul_apply]
  have eq : σ • ((Z.map T r).comp (P.insert W Z μ (s.comp g))) =
      (T.insert T T (ν.comp τ) ((W.map T θ).comp s)).comp
        ((Q.map T e).comp (P.right Q g)) := by
    apply P.hom_ext
    intro x c
    simp only [smul_apply, ContinuousLinearMap.comp_apply, right_tmul, map_tmul, insert_tmul]
    rw [W.source_project Z T θ e r μ ν hμ, hτ, map_smul, scale]
  exact DFunLike.congr_fun eq z

end HomDescent.Projective
