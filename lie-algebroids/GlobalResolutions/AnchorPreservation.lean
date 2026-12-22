module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

@[expose] public section

/-!
# Finite limits of anchored objects

The forgetful functor from the slice creates pullbacks. An invertible
anchor at a terminal object ensures that the lift also preserves that
terminal object, which suffices for preservation of finite limits.
-/

open CategoryTheory CategoryTheory.Limits

namespace GlobalResolutions.Relative

variable {C B : Type*} [Category.{0} C] [Category.{0} B] [HasPullbacks C]

/-- A chosen terminal object and pullbacks give all finite limits. -/
theorem hasFiniteLimits_of_terminal (Z : C) (hZ : IsTerminal Z) : HasFiniteLimits C := by
  have := hZ.hasTerminal
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

/-- Lift a pullback-preserving functor along an anchor that is invertible
at the terminal object. The lifted functor preserves finite limits. -/
theorem anchor_preservesFiniteLimits (S : C ⥤ B) [PreservesLimitsOfShape WalkingCospan S]
    {T : B} (ρ : S ⟶ (Functor.const C).obj T) (Z : C) (hZ : IsTerminal Z)
    (hρ : IsIso (ρ.app Z)) : PreservesFiniteLimits (Over.lift S ρ) := by
  have := hZ.hasTerminal
  let e : (Over.lift S ρ).obj Z ≅ Over.mk (𝟙 T) :=
    Over.isoMk (asIso (ρ.app Z)) (Category.comp_id _)
  have : PreservesLimit (Functor.empty.{0} C) (Over.lift S ρ) :=
    preservesLimit_of_preserves_limit_cone hZ
      ((isLimitMapConeEmptyConeEquiv _ _).symm (Over.mkIdTerminal.ofIso e.symm))
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (Over.lift S ρ)
  have : PreservesLimitsOfShape WalkingCospan (Over.lift S ρ ⋙ Over.forget T) :=
    inferInstanceAs (PreservesLimitsOfShape WalkingCospan S)
  have : PreservesLimitsOfShape WalkingCospan (Over.lift S ρ) :=
    preservesLimitsOfShape_of_reflects_of_preserves (Over.lift S ρ) (Over.forget T)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks _

end GlobalResolutions.Relative
