module

public import BanachK.Factorization
public import BanachK.KZeroContinuity
public import BanachK.WienerColimit

/-!
# Injectivity of `K₋₁` along approximate colimits

This is the second part of Theorem B.5 for explicit systems of rings: if the complete normed rings
`A i` approximate the normed ring `B`, then a class in `K₋₁(A i)` which vanishes in `K₋₁(B)`
vanishes at a later stage.

A class in `K₋₁(A i)` is represented by `x` in `K₀(A i[z, z⁻¹])`. If it vanishes over `B`, then `x`
becomes a sum of classes from `B[z]` and `B[z⁻¹]`. We push these to the rings of absolutely summable
series in `z` and in `z⁻¹`, where continuity of `K₀` provides classes at some stage. Over the Wiener
ring of a later stage, `x` is the sum of these two classes, again by continuity of `K₀`. The
comparison with the Wiener ring (`mem_extendedClasses_of_wiener`) then shows that the image of `x`
represents zero in `K₋₁(A l)` at that later stage `l`.
-/

@[expose] public section

namespace BanachK

open CategoryTheory

universe v w u

section Naturality

variable {E F : Type*} [NormedRing E] [NormedRing F] (f : E →+* F) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)

theorem map_wienerMap_toWiener (x : KZero (LaurentPolynomial E)) :
    KZero.map (Wiener.map f hf) (KZero.map (toWiener E) x) =
      KZero.map (toWiener F) (KZero.map (laurentMap f) x) :=
  KZero.map_map_comm (Wiener.map_toWiener f hf) x

theorem map_wienerMap_subtype (S : AddSubmonoid ℤ) (x : KZero (Wiener.supported (E := E) S)) :
    KZero.map (Wiener.map f hf) (KZero.map (Wiener.supported S).subtype x) =
      KZero.map (Wiener.supported S).subtype (KZero.map (Wiener.mapSupported f hf S) x) :=
  KZero.map_map_comm (fun y ↦ (Wiener.coe_mapSupported f hf S y).symm) x

end Naturality

variable {J : Type w} [Category.{v} J] {A : J → Type u} [∀ i, NormedRing (A i)]
  {B : Type*} [NormedRing B] {f : ∀ ⦃i j : J⦄, (i ⟶ j) → A i →+* A j} {g : ∀ i, A i →+* B}

/-- **Injectivity of `K₋₁`.** Let `A i` be a filtered system of complete normed rings and short maps
which approximates the normed ring `B`. A class in `K₋₁(A i)` which vanishes in `K₋₁(B)` vanishes at
a later stage. -/
theorem ApproxColimit.exists_kNegOne_map_eq_zero [IsFiltered J] [∀ i, CompleteSpace (A i)]
    (h : ApproxColimit A f g) {i : J} (x : KNegOne (A i)) (hx : KNegOne.map (g i) x = 0) :
    ∃ (j : J) (φ : i ⟶ j), KNegOne.map (f φ) x = 0 := by
  obtain ⟨x, rfl⟩ := KNegOne.mk_surjective x
  rw [KNegOne.map_mk, KNegOne.mk_eq_zero_iff, mem_extendedClasses] at hx
  obtain ⟨yp, ym, hy⟩ := hx
  -- the images of `yp` and `ym` over `Wiener.nonneg B` and `Wiener.nonpos B` come from some stages
  have hp := h.supported Wiener.nonnegExponents
  have hm := h.supported Wiener.nonposExponents
  obtain ⟨j₁, wp, hwp⟩ := hp.exists_kZero_map_eq (KZero.map (polyToNonneg B) yp)
  obtain ⟨j₂, wm, hwm⟩ := hm.exists_kZero_map_eq (KZero.map (polyToNonpos B) ym)
  -- move everything to a common stage
  let k := IsFiltered.max₃ i j₁ j₂
  let φ : i ⟶ k := IsFiltered.firstToMax₃ i j₁ j₂
  replace hwp := (KZero.map_map_of_eq (hp.to_map (IsFiltered.secondToMax₃ i j₁ j₂)) wp).trans hwp
  replace hwm := (KZero.map_map_of_eq (hm.to_map (IsFiltered.thirdToMax₃ i j₁ j₂)) wm).trans hwm
  set wp' := KZero.map (Wiener.mapSupported (f (IsFiltered.secondToMax₃ i j₁ j₂)) _ _) wp
  set wm' := KZero.map (Wiener.mapSupported (f (IsFiltered.thirdToMax₃ i j₁ j₂)) _ _) wm
  -- the difference between `x` and these classes vanishes over the Wiener ring of `B`, hence over
  -- the Wiener ring of a later stage
  obtain ⟨l, ψ, hψ⟩ := h.wiener.exists_kZero_map_eq_zero (i := k)
    (KZero.map (toWiener (A k)) (KZero.map (laurentMap (f φ)) x) -
      (KZero.map (Wiener.nonneg (A k)).subtype wp' + KZero.map (Wiener.nonpos (A k)).subtype wm'))
    (by
      rw [map_sub, map_add, map_wienerMap_toWiener, map_wienerMap_subtype, map_wienerMap_subtype,
        hwp, hwm, map_laurentMap_laurentMap (h.to_map φ), ← hy, map_add, sub_eq_zero]
      exact congrArg₂ _ (KZero.map_map_comm (fun p ↦ (coe_polyToNonneg p).symm) yp)
        (KZero.map_map_comm (fun p ↦ (coe_polyToNonpos p).symm) ym))
  refine ⟨l, φ ≫ ψ, ?_⟩
  rw [KNegOne.map_mk, KNegOne.mk_eq_zero_iff]
  rw [map_sub, map_add, map_wienerMap_toWiener, map_wienerMap_subtype, map_wienerMap_subtype,
    map_laurentMap_laurentMap (h.map_map φ ψ), sub_eq_zero] at hψ
  exact mem_extendedClasses_of_wiener _ _ _ hψ

end BanachK
