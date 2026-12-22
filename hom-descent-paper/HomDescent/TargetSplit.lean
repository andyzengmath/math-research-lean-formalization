module

public import HomDescent.Projected

/-!
# Target differential from its values on generators

The connection on a generator is the sum of its projected components.
Leibniz inserts the parity of the acting coefficient. Density of the pure
tensors then gives the decomposition on the whole target.
-/

@[expose] public section

noncomputable section
namespace HomDescent

universe ui us ux ua ub ud

variable {B : Blocks.{ui,us,ux}} {P : Factors B} {L : B.ModuleLevels}
  {G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower} {R : G.Regularizer}

/-- Coefficient coordinates, the regular action and the connection on generators. -/
structure TargetConnection (A : GeneratorCoordinates P L G R)
    (F : ∀ k : Fin (R.N + 1), Component A k.val) where
  coeff : ∀ n, G.A n →ₗ[ℂ] L.K n
  unit : ∀ n, G.C →L[ℂ] L.N n
  pure : ∀ n z c, A.out n ((G.tensor n).tmul z c) = (L.tgt n).act (coeff n z) (unit n c)
  differential : ∀ n z, (L.coeff n).d (coeff n z) = coeff n (R.d n z)
  parity : ∀ n z, (L.coeff n).parity (coeff n z) = coeff n (A.parity n z)
  action : ∀ n z w c, (L.tgt n).act (coeff n z) (A.out n ((G.tensor n).tmul w c)) =
    A.out n ((G.tensor n).tmul (A.mul n z w) c)
  generator : ∀ n c, (L.tgt n).d (unit n c) = ∑ k, A.out n ((F k).targetValue n c)

namespace TargetConnection

variable {A : GeneratorCoordinates P L G R} {F : ∀ k : Fin (R.N + 1), Component A k.val}
  (D : TargetConnection A F)

theorem action_out (n : ℕ) (z : G.A n) (y : (G.tensor n).X) :
    (L.tgt n).act (D.coeff n z) (A.out n y) =
      A.out n ((G.tensor n).map (G.tensor n) (A.mul n z) y) := by
  have h : ((L.tgt n).act (D.coeff n z)).comp (A.out n).toContinuousLinearMap =
      (A.out n).toContinuousLinearMap.comp
        ((G.tensor n).map (G.tensor n) (A.mul n z)) := by
    apply (G.tensor n).hom_ext
    intro w c
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Projective.map_tmul]
    exact D.action n z w c
  exact DFunLike.congr_fun h y

theorem output_tmul (k : Fin (R.N + 1)) (n : ℕ) (z : G.A n) (c : G.C) :
    (F k).output n (A.out n ((G.tensor n).tmul z c)) =
      (L.tgt n).act (D.coeff n (A.parity n z)) (A.out n ((F k).targetValue n c)) := by
  rw [Component.output_out, Component.targetAt, Projective.insert_tmul,
    ContinuousLinearMap.comp_apply, D.action_out]

include D

theorem split_tmul (n : ℕ) (z : G.A n) (c : G.C) :
    (L.tgt n).d (A.out n ((G.tensor n).tmul z c)) =
      A.out n ((G.tensor n).tmul (R.d n z) c) +
        ∑ k, (F k).output n (A.out n ((G.tensor n).tmul z c)) := by
  simp only [D.output_tmul]
  rw [D.pure n z c, (L.tgt n).leibniz, D.differential, D.parity, D.generator, map_sum,
    D.pure n (R.d n z) c]

/-- The full target splitting required by the Hom differential calculation. -/
theorem split (n : ℕ) (y : (G.tensor n).X) :
    (L.tgt n).d (A.out n y) = A.out n ((G.tensor n).map (G.tensor n) (R.d n) y) +
      ∑ k, (F k).output n (A.out n y) := by
  have h : (L.tgt n).d.comp (A.out n).toContinuousLinearMap =
      (A.out n).toContinuousLinearMap.comp ((G.tensor n).map (G.tensor n) (R.d n)) +
        ∑ k, ((F k).output n).comp (A.out n).toContinuousLinearMap := by
    apply (G.tensor n).hom_ext
    intro z c
    simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply, Projective.map_tmul]
    exact D.split_tmul n z c
  have hy := DFunLike.congr_fun h y
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply] at hy
  exact hy

end TargetConnection
end HomDescent
