module

public import GlobalResolutions.Plots

@[expose] public section

/-!
# Regularity of the cochain operators

The inner faces omit neither endpoint. In each prism summand the
degeneracy repeats the frame at the transition. These two observations
make all the signed sums regular in the same pair of frames.
-/

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Raw.Plots

universe u v

variable {R : Type v} [Ring R] [Coeff R] {D : Tests R} {X Y : SSet.{u}}
    {P : Plots D X} {Q : Plots D Y} {z : Cochain X R} {y : Cochain Y R}

/-- Inner faces preserve both endpoint frames. -/
theorem Regular.differential (hz : P.Regular z) : P.Regular (Raw.differential z) := by
  intro i n x a hx
  cases n with
  | zero =>
    simp only [differential_zero, Pi.zero_apply, map_zero]
    exact (D.regular i).zero_mem
  | succ n =>
    simp only [differential_succ, Prism.innerCochain, Prism.inner, map_sum, map_zsmul]
    apply Tests.sum_mem
    intro j
    have ht := hz.restrict hx (SimplexCategory.δ j.castSucc.succ) 0 (Fin.last (n + 1))
      (Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j.castSucc))
      (Fin.succAbove_ne_last_last (a := j.castSucc.succ) (by
        rw [← Fin.succ_last]
        exact fun he => j.castSucc_lt_last.ne (Fin.succ_injective _ he)))
    exact (D.regular i).toAddSubgroup.zsmul_mem ht _

/-- On a fixed base, the map preserves the vertex frames. -/
def Maps (P : Plots D X) (Q : Plots D Y) (f : X ⟶ Y) : Prop :=
  ∀ ⦃i n x a⦄, P.family i n x a → Q.family i n (fun t => f.app _ (x t)) a

/-- Each constant parameter simplex acts on plots with their given frames.
This is a condition on the cylinder map, before forming the alternating prism. -/
def Cylinder (P : Plots D X) (Q : Plots D Y) {f g : X ⟶ Y} (H : SSet.Homotopy f g) : Prop :=
  ∀ ⦃i n x a⦄, P.family i n x a → ∀ τ : Δ[1] _⦋n⦌,
    Q.family i n (fun t => H.h.app _ (x t, τ)) a

theorem Maps.pull {f : X ⟶ Y} (hf : P.Maps Q f) (hy : Q.Regular y) :
    P.Regular (pullback R f y) := fun _ _ _ _ hx => hy (hf hx)

theorem Cylinder.prism {f g : X ⟶ Y} {H : SSet.Homotopy f g}
    (hH : P.Cylinder Q H) (hy : Q.Regular y) : P.Regular (prismMap H y) := by
  intro i n x a hx
  simp only [prismMap_val, Prism.prismCochain, Prism.prism, map_sum, map_zsmul]
  apply Tests.sum_mem
  intro j
  have hrep := P.restrict hx (SimplexCategory.σ j)
  let τ : Δ[1] _⦋n + 1⦌ := SSet.stdSimplex.objMk₁ j.succ.castSucc
  have ht := hy (hH hrep τ)
  change (fun t => coords (a (j.predAbove 0) t) (a (j.predAbove (Fin.last (n + 1))) t)
    (y.val (n + 1) (H.toSimplicialObjectHomotopy.h j (x t)))) ∈ D.regular i at ht
  rw [Fin.predAbove_right_zero, Fin.predAbove_right_last] at ht
  exact (D.regular i).toAddSubgroup.zsmul_mem ht _

/-- Normalized Hom cochains regular in all the allowed frames. -/
def morphisms (P : Plots D X) : Subring (Cochain X R) := P.regular ⊓ normalized X R

structure Admissible (P : Plots D X) (V : TwistedPrism.Twisting (algebra X R)) : Prop where
  regular : P.Regular V.r
  unit : V.r.StrictUnit

variable {f g : X ⟶ Y}

theorem Admissible.pull {V : TwistedPrism.Twisting (algebra Y R)}
    (hV : Q.Admissible V) (hf : P.Maps Q f) : P.Admissible ((endpoint R f).pull V) :=
  ⟨hf.pull hV.regular, pull_strictUnit f hV.unit⟩

theorem Maps.on_morphisms (hf : P.Maps Q f) :
    Set.MapsTo (endpoint R f).map Q.morphisms P.morphisms :=
  fun _ hy => ⟨hf.pull hy.1, pullback_normalized f hy.2⟩

theorem Cylinder.on_morphisms {H : SSet.Homotopy f g} (hH : P.Cylinder Q H) :
    Set.MapsTo (cylinder R H).P Q.morphisms P.morphisms :=
  fun _ hy => ⟨hH.prism hy.1, prism_normalized H hy.2⟩

theorem Cylinder.gauge {H : SSet.Homotopy f g} (hH : P.Cylinder Q H)
    {V : TwistedPrism.Twisting (algebra Y R)} (hV : Q.Admissible V) :
    (cylinder R H).U V ∈ P.morphisms :=
  ⟨hH.prism hV.regular, gauge_normalized H hV.unit⟩

theorem stable {W V : TwistedPrism.Twisting (algebra X R)} (hW : P.Admissible W)
    (hV : P.Admissible V) : (algebra X R).Stable P.morphisms W V := by
  intro m x hx hm
  have hr : P.Regular x := hm.1
  have right : x * V.r ∈ P.regular := hr.mul hV.regular
  exact ⟨P.regular.sub_mem (P.regular.add_mem hr.differential (hW.regular.mul hr))
    (P.regular.toAddSubgroup.zsmul_mem right (koszul m)), normalized_stable hW.unit hV.unit hx hm.2⟩

end GlobalResolutions.Raw.Plots
