module

public import GlobalResolutions.BarInputCochain
public import GlobalResolutions.BarParameters

@[expose] public section

/-!
# Changing the parameter in the Taylor cochain operations

Precomposition acts only on the external variable. In particular it
commutes with the differential in the simplex variables. These are
identities of values for arbitrary maps of parameter sets.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E F A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (g : F → E) (y : F)

theorem faceSeries_family : faceSeries m (family f g) y = faceSeries m f (g y) := by
  unfold faceSeries
  apply congrArg Face.onFaces
  funext q e
  exact series_family m (fun i => e.pull (f i)) g y

theorem changeParameter_homDifferential (t : ℤ) (l a b : Forms E A p) :
    homDifferential t (changeParameter g l) (changeParameter g a) (changeParameter g b) =
      changeParameter g (homDifferential t l a b) := by
  rw [homDifferential, changeParameter_differential,
    changeParameter_product, changeParameter_product]
  rfl

theorem Change.replace_family {b : ℕ} (c : Change k b) (a : Forms E A p) :
    c.replace (family f g) (changeParameter g a) = family (c.replace f a) g := by
  funext i
  simp only [family, Function.comp_apply, Change.replace, Pattern.replace]
  cases origin c.1.total c.2 i <;> rfl

theorem homCochain_family : homCochain m (family f g) y = homCochain m f (g y) := by
  unfold homCochain
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show homDifferential (m a) (family f g (.inl a.succ)) (family f g (.inr a))
      (family f g (.inl a.castSucc)) = _ from
    changeParameter_homDifferential g (m a) (f (.inl a.succ)) (f (.inr a)) (f (.inl a.castSucc)),
    Change.replace_family, faceSeries_family]

theorem compositionCochain_family :
    compositionCochain m (family f g) y = compositionCochain m f (g y) := by
  unfold compositionCochain
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only
  erw [changeParameter_product g, Change.replace_family, faceSeries_family]

theorem frontSeries_family (a : Fin (k + 1)) :
    frontSeries m (family f g) y a = frontSeries m f (g y) a :=
  faceSeries_family (frontDegrees m a) (fun i => f (frontInput a i)) g y

theorem backSeries_family (a : Fin (k + 1)) :
    backSeries m (family f g) y a = backSeries m f (g y) a :=
  faceSeries_family (backDegrees m a) (fun i => f (backInput a i)) g y

end GlobalResolutions.Kernel.Bar
