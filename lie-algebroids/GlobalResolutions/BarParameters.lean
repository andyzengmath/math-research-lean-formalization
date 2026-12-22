module

public import GlobalResolutions.BarSums
public import GlobalResolutions.TwistParameters

@[expose] public section

/-!
# External parameters of the two bar sums

The new parameters need no regularity for this calculation. Every
integral and every simplex derivative holds them fixed. In particular
the two sums in parameter coordinates represent the original values.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E F A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Precompose only the external variable of one form. -/
def changeParameter (g : F → E) (v : Forms E A p) : Forms F A p :=
  fun a z => v a (g z.1, z.2)

variable (m : Fin k → ℤ) (f : Input k → Forms E A p) (g : F → E)

/-- The same parameter map on every structure letter and morphism. -/
def family : Input k → Forms F A p := changeParameter g ∘ f

theorem series_family (y : F) : series m (family f g) y = series m f (g y) := by
  refine tsum_congr fun j => ?_
  cases p with
  | zero =>
    simp only [word_zero, vertexTerm, family, Function.comp_apply, changeParameter]
  | succ d => exact blockTerm_reparam m f g j y

theorem changeParameter_differential (v : Forms E A p) :
    differential (changeParameter g v) = changeParameter g (differential v) := by
  funext a z
  cases a using Fin.cases with
  | zero => rfl
  | succ i => rfl

theorem changeParameter_product (t : ℤ) (v w : Forms E A p) :
    product t (changeParameter g v) (changeParameter g w) = changeParameter g (product t v w) := by
  funext a z
  apply ContinuousAlternatingMap.ext
  intro u
  change _ = product t v w a (g z.1, z.2) u
  rw [product_eval, product_eval]
  rfl

namespace Operation

variable (o : Operation)

theorem value_family (c : Change k o.removed) :
    o.value m (family f g) c = changeParameter g (o.value m f c) := by
  cases o with
  | unary => exact changeParameter_differential g _
  | binary => exact changeParameter_product g _ _ _

theorem inputs_family (c : Change k o.removed) :
    o.inputs m (family f g) c = family (o.inputs m f c) g := by
  funext i
  rw [inputs, value_family]
  simp only [inputs, family, Function.comp_apply, Change.replace, Pattern.replace]
  cases origin c.1.total c.2 i <;> rfl

theorem total_family (y : F) : o.total m (family f g) y = o.total m f (g y) := by
  simp only [total, inputs_family, series_family]

end Operation

theorem fullFaces_family (y : F) : fullFaces m (family f g) y = fullFaces m f (g y) := by
  cases p with
  | zero => rfl
  | succ r =>
    change faces m (family f g) y = faces m f (g y)
    unfold faces
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg ((-1 : ℝ) ^ i.val • ·) (series_family m (faceInput f i) g y)

theorem cutAtSplit_family (r q : ℕ) (h : r + q = p) (y : F) :
    cutAtSplit m (family f g) r q h y = cutAtSplit m f r q h (g y) := by
  subst p
  change cuts r q m (family f g) y = cuts r q m f (g y)
  unfold cuts
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrArg ((-1 : ℝ) ^ cutSign m a r q • ·) (congrArg₂ (· * ·)
    (series_family (frontDegrees m a) (cutFront r q f a) g y)
    (series_family (backDegrees m a) (cutBack r q f a) g y))

theorem allCuts_family (y : F) : allCuts m (family f g) y = allCuts m f (g y) :=
  Finset.sum_congr rfl fun _ _ => cutAtSplit_family m f g _ _ _ y

theorem inputSum_family (y : F) : inputSum m (family f g) y = inputSum m f (g y) := by
  simp only [inputSum, Operation.total_family]

theorem outputSum_family (y : F) : outputSum m (family f g) y = outputSum m f (g y) := by
  simp only [outputSum, fullFaces_family, allCuts_family]

end GlobalResolutions.Kernel.Bar
