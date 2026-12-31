module

public import GlobalResolutions.ScalarFamilyParameter
public import Mathlib.CategoryTheory.Category.Basic

@[expose] public section

/-!
# Euclidean test opens and their smooth maps

An arrow acts on the source open itself. Its ambient representative is extended
by zero for use with parameter substitutions. Only agreement on the source
enters the category laws and the realization of a given smooth map.
-/

open CategoryTheory Set
open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Kernel.Bar

namespace SmoothParameter

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Set F} {P : Set E} {g k : F → E}

theorem congr (hg : SmoothParameter g Q P) (h : EqOn g k Q) : SmoothParameter k Q P := by
  refine ⟨hg.maps.congr h, fun x hx => ?_⟩
  obtain ⟨W, G, ho, hxW, hs, he⟩ := hg.smooth x hx
  exact ⟨W, G, ho, hxW, hs, (h.symm.mono inter_subset_left).trans he⟩

theorem contDiffOn (hg : SmoothParameter g Q P) : ContDiffOn ℝ ∞ g Q := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  obtain ⟨W, G, ho, hxW, hs, he⟩ := hg.smooth x hx
  exact ⟨W, ho, hxW, (hs.mono inter_subset_right).congr he⟩

theorem of_contDiffOn (hm : MapsTo g Q P) (ho : IsOpen Q) (hs : ContDiffOn ℝ ∞ g Q) :
    SmoothParameter g Q P :=
  ⟨hm, fun _ hx => ⟨Q, g, ho, hx, hs, fun _ _ => rfl⟩⟩

end SmoothParameter

/-- A Euclidean open, including dimension zero and the empty open. -/
structure TestOpen where
  dim : ℕ
  domain : Set (Fin dim → ℝ)
  isOpen : IsOpen domain

namespace TestOpen

variable {U V X : TestOpen}

/-- Extend a map of opens to a representative on the ambient coordinate space. -/
def extend (f : U.domain → V.domain) : (Fin U.dim → ℝ) → Fin V.dim → ℝ := by
  classical
  exact fun x => if hx : x ∈ U.domain then (f ⟨x, hx⟩).val else 0

theorem extend_apply (f : U.domain → V.domain) {x} (hx : x ∈ U.domain) :
    extend f x = (f ⟨x, hx⟩).val := by
  simp only [extend, dite_eq_left hx]

theorem extend_comp (f : U.domain → V.domain) (g : V.domain → X.domain) :
    EqOn (extend (g ∘ f)) (extend g ∘ extend f) U.domain := by
  intro x hx
  rw [Function.comp_apply, extend_apply _ hx, extend_apply f hx,
    extend_apply g (f ⟨x, hx⟩).property]
  rfl

/-- Smooth maps of test opens. -/
structure Hom (U V : TestOpen) where
  toFun : U.domain → V.domain
  smooth' : SmoothParameter (extend toFun) U.domain V.domain

instance instSmallCategory : SmallCategory TestOpen where
  Hom := Hom
  id U := ⟨id, (SmoothParameter.id U.domain).congr fun _ hx =>
    (extend_apply (U := U) (V := U) id hx).symm⟩
  comp f g := ⟨g.toFun ∘ f.toFun,
    (g.smooth'.comp f.smooth').congr (extend_comp f.toFun g.toFun).symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def Hom.ambient (f : U ⟶ V) : (Fin U.dim → ℝ) → Fin V.dim → ℝ :=
  extend f.toFun

theorem Hom.smooth (f : U ⟶ V) : SmoothParameter f.ambient U.domain V.domain :=
  f.smooth'

theorem ambient_apply (f : U ⟶ V) {x} (hx : x ∈ U.domain) :
    f.ambient x = (f.toFun ⟨x, hx⟩).val :=
  extend_apply _ hx

@[ext (iff := false)]
theorem hom_ext {f g : U ⟶ V} (h : EqOn f.ambient g.ambient U.domain) : f = g := by
  have he : f.toFun = g.toFun := by
    funext x
    apply Subtype.ext
    exact (ambient_apply f x.property).symm.trans
      ((h x.property).trans (ambient_apply g x.property))
  cases f
  cases g
  congr

theorem ambient_id (U : TestOpen) : EqOn (𝟙 U : U ⟶ U).ambient id U.domain :=
  fun _ hx => ambient_apply (𝟙 U) hx

theorem ambient_comp (f : U ⟶ V) (g : V ⟶ X) :
    EqOn (f ≫ g).ambient (g.ambient ∘ f.ambient) U.domain :=
  extend_comp f.toFun g.toFun

variable {g k : (Fin U.dim → ℝ) → Fin V.dim → ℝ}

/-- Realize a change of parameter, discarding its values outside the source. -/
def ofSmooth (hg : SmoothParameter g U.domain V.domain) : U ⟶ V where
  toFun := MapsTo.restrict g U.domain V.domain hg.maps
  smooth' := hg.congr fun _ hx => (extend_apply (MapsTo.restrict g _ _ hg.maps) hx).symm

theorem ambient_ofSmooth (hg : SmoothParameter g U.domain V.domain) :
    EqOn (ofSmooth hg).ambient g U.domain :=
  fun _ hx => ambient_apply (ofSmooth hg) hx

theorem ofSmooth_eq_iff (hg : SmoothParameter g U.domain V.domain)
    (hk : SmoothParameter k U.domain V.domain) :
    ofSmooth hg = ofSmooth hk ↔ EqOn g k U.domain := by
  constructor
  · intro h
    exact (ambient_ofSmooth hg).symm.trans (h.symm ▸ ambient_ofSmooth hk)
  · intro h
    exact hom_ext ((ambient_ofSmooth hg).trans (h.trans (ambient_ofSmooth hk).symm))

/-- Every ordinary smooth map between Euclidean opens gives an arrow. -/
def ofContDiffOn (hm : MapsTo g U.domain V.domain) (hs : ContDiffOn ℝ ∞ g U.domain) : U ⟶ V :=
  ofSmooth (SmoothParameter.of_contDiffOn hm U.isOpen hs)

theorem ambient_ofContDiffOn (hm : MapsTo g U.domain V.domain)
    (hs : ContDiffOn ℝ ∞ g U.domain) : EqOn (ofContDiffOn hm hs).ambient g U.domain :=
  ambient_ofSmooth (SmoothParameter.of_contDiffOn hm U.isOpen hs)

end TestOpen

end GlobalResolutions.Kernel.Bar
