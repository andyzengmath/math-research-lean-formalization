module

public import GlobalResolutions.CECochainLeibniz
public import GlobalResolutions.CECochainOperator
public import GlobalResolutions.CESignedCupDifferential

@[expose] public section

/-!
# The product rule for the real CE operator
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

variable {G} {A : Type*} [CommRing A] [Algebra ℝ A]
    {b : Module.End ℝ (Split ℝ G)} {T : Split ℝ G →ₗ[ℝ] Module.End ℝ A}

theorem CoderivationLaw.ceOperator_leibniz (hb : CoderivationLaw G (-1) b)
    (hT : CochainDegree G 1 T) (hDer : ∀ t a c, T t (a * c) = T t a * c + a * T t c)
    (f g : Split ℝ G →ₗ[ℝ] A) :
    ceOperator G b T (signedConvolution A G f g) =
      signedConvolution A G (ceOperator G b T f) g +
      signedConvolution A G (f.comp (weightSign G (-1))) (ceOperator G b T g) := by
  have hd : preDifferential G b (signedConvolution A G f g) =
      signedConvolution A G (preDifferential G b f) g +
      signedConvolution A G (f.comp (weightSign G (-1))) (preDifferential G b g) :=
    hb.preDifferential_cup (LinearMap.mul ℝ A) f g
  rw [ceOperator_apply, ceOperator_apply, ceOperator_apply, hd, hT.action_leibniz hDer,
    ← signedCup_mul _ _ (_ + _), ← signedCup_mul _ _ _ (_ + _),
    ← cupBilinear_apply, ← cupBilinear_apply G _ _ (_ + _), map_add, LinearMap.add_apply,
    map_add]
  exact add_add_add_comm _ _ _ _

theorem CoderivationLaw.ceOperator_leibniz_degree (hb : CoderivationLaw G (-1) b)
    (hT : CochainDegree G 1 T) (hDer : ∀ t a c, T t (a * c) = T t a * c + a * T t c)
    {p : ℤ} {f : Split ℝ G →ₗ[ℝ] A} (hf : CochainDegree G p f)
    (g : Split ℝ G →ₗ[ℝ] A) :
    ceOperator G b T (signedConvolution A G f g) =
      signedConvolution A G (ceOperator G b T f) g +
      koszul p • signedConvolution A G f (ceOperator G b T g) := by
  rw [hb.ceOperator_leibniz hT hDer, hf.sign, ← signedCup_mul _ _ (koszul p • f),
    ← cupBilinear_apply, map_zsmul, LinearMap.smul_apply]
  rfl

end GlobalResolutions.Kernel.CE
