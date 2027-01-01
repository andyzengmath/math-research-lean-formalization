module

public import GlobalResolutions.CohesiveGraded
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Cohesive modules over a commutative dg algebra

Let `𝓑` be a commutative dg algebra over the real numbers, let `A` be a commutative algebra, and let
`f` be a homomorphism from `A` to the part of degree zero of `𝓑`. The main example is the
Chevalley–Eilenberg algebra `𝓑` of a Lie algebroid or an `L∞`-algebroid over a manifold `M`, where
`A` is the algebra of the smooth functions on `M`. In this case a cohesive module over `𝓑` is a
representation up to homotopy of the algebroid on a graded vector bundle over `M`.

A cohesive module (`GlobalResolutions.CohesiveModule`) is a graded finitely generated projective
`A`-module `V` with a flat superconnection: a real linear map `D` of degree one on the graded right
`𝓑`-module `V ⊗_A B` which satisfies

  `D (z · b) = D z · b + (-1) ^ |z| z · d b` and `D ∘ D = 0`.

The differential of a function need not be zero, and `𝓑` can have elements of negative degree.

The morphisms of degree `m` from `(V, D)` to `(V', D')` are the right `𝓑`-linear maps
`F : V ⊗_A B → V' ⊗_A B` of degree `m`. They form the complex `CohesiveModule.homComplex` with the
differential `d F = D' ∘ F - (-1) ^ m F ∘ D`. A morphism is determined by the values `F (x ⊗ 1)`,
and each `A`-linear map `V → V' ⊗_A B` of degree `m` extends to a morphism
(`GradedProjective.Hom.ofValues`).

The composition is associative with the identities as units (`GradedProjective.Hom.comp_assoc`,
`id_comp`, `comp_id`), the Leibniz rule `d (G ∘ F) = d G ∘ F + (-1) ^ n G ∘ d F` holds for `G` of
degree `n` (`CohesiveModule.dHom_comp`), and the identities are closed (`CohesiveModule.dHom_id`).
So the cohesive modules over `𝓑` are the objects of a dg category.
-/

@[expose] public section

noncomputable section

open CategoryTheory HolFol GlobalResolutions.Kernel.Balanced

namespace GlobalResolutions

universe u v w

variable {A : Type u} [CommRing A] [Algebra ℝ A] {B : Type v} [Ring B] [Algebra ℝ B]
  {𝓑 : Cdga ℝ B} {f : 𝓑.Functions A}

/-! ### Right linear maps -/

namespace GradedProjective

/-- The real vector space of the right `𝓑`-linear maps `V ⊗_A B → W ⊗_A B` of degree `m`. -/
def Hom (V W : GradedProjective.{u, w} A) (f : 𝓑.Functions A) (m : ℤ) :
    Submodule ℝ (V.Tensor f →ₗ[ℝ] W.Tensor f) where
  carrier := {F | Morphism (V.tensor f) (W.tensor f) m F}
  add_mem' := Morphism.add
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => by simp⟩
  smul_mem' c _ hF := hF.smul c

namespace Hom

variable {V W X Y : GradedProjective.{u, w} A} {k l m n p q : ℤ}

theorem mem_iff {F : V.Tensor f →ₗ[ℝ] W.Tensor f} :
    F ∈ Hom V W f m ↔ Morphism (V.tensor f) (W.tensor f) m F := Iff.rfl

theorem apply_mem (F : Hom V W f m) {i : ℤ} {z : V.Tensor f}
    (hz : z ∈ (V.tensor f).grade.part i) : F.1 z ∈ (W.tensor f).grade.part (i + m) :=
  F.2.degree hz

/-- The elements of `Hom V W f m` are linear with respect to the right action of `𝓑`. -/
theorem apply_act (F : Hom V W f m) (z : V.Tensor f) (b : B) :
    F.1 ((V.tensor f).act z b) = (W.tensor f).act (F.1 z) b := F.2.linear z b

theorem sub_apply (F G : Hom V W f m) (z : V.Tensor f) : (F - G).1 z = F.1 z - G.1 z := rfl

theorem apply_tmul (F : Hom V W f m) (x : V) (b : B) :
    F.1 (V.tmul f x b) = (W.tensor f).act (F.1 (V.tmul f x 1)) b := by
  rw [tmul_eq_act, apply_act]

/-! #### The values on generators -/

/-- A right linear map is determined by its values on the elements `x ⊗ 1`. -/
theorem ext_tmul_one {F G : Hom V W f m} (h : ∀ x, F.1 (V.tmul f x 1) = G.1 (V.tmul f x 1)) :
    F = G := Subtype.ext (F.2.ext_gen_one G.2 h)

/-- The values of a right linear map on the elements `x ⊗ 1` are `A`-linear in `x`. -/
theorem apply_smul_tmul_one (F : Hom V W f m) (a : A) (x : V) :
    F.1 (V.tmul f (a • x) 1) = (W.tensor f).act (F.1 (V.tmul f x 1)) (f.toAlgHom a) := by
  rw [smul_tmul_eq_act, apply_act]

section OfValues

variable (F : V →ₗ[ℝ] W.Tensor f)
  (degree : ∀ i, ∀ x ∈ V.grade.part i, F x ∈ (W.tensor f).grade.part (i + m))
  (linear : ∀ (a : A) (x : V), F (a • x) = (W.tensor f).act (F x) (f.toAlgHom a))

include degree linear in
theorem morphismAlong_of_values : MorphismAlong V.right (W.tensor f) f.scalarMap m F where
  degree {i x} hx := degree i x hx
  linear x a := linear a x

/-- The right linear map of degree `m` with the values `F x` on the elements `x ⊗ 1`, for an
`A`-linear map `F : V → W ⊗_A B` of degree `m`. It sends `x ⊗ b` to `F x · b`. -/
def ofValues : Hom V W f m :=
  ⟨extendAlong (morphismAlong_of_values F degree linear), extendAlong_morphism _⟩

theorem ofValues_tmul (x : V) (b : B) :
    (ofValues F degree linear).1 (V.tmul f x b) = (W.tensor f).act (F x) b := rfl

theorem ofValues_tmul_one (x : V) : (ofValues F degree linear).1 (V.tmul f x 1) = F x :=
  extendAlong_gen_one (morphismAlong_of_values F degree linear) x

theorem eq_ofValues (G : Hom V W f m) (h : ∀ x, G.1 (V.tmul f x 1) = F x) :
    G = ofValues F degree linear :=
  ext_tmul_one fun x => by rw [h, ofValues_tmul_one]

include degree linear in
/-- An `A`-linear map `F : V → W ⊗_A B` of degree `m` extends uniquely to a right linear map of
degree `m` on `V ⊗_A B`. -/
theorem existsUnique_values : ∃! G : Hom V W f m, ∀ x, G.1 (V.tmul f x 1) = F x :=
  ⟨ofValues F degree linear, ofValues_tmul_one F degree linear, eq_ofValues F degree linear⟩

end OfValues

/-! #### Composition -/

/-- The identity. -/
def id (V : GradedProjective.{u, w} A) (f : 𝓑.Functions A) : Hom V V f 0 :=
  ⟨LinearMap.id, Morphism.id _⟩

/-- The composition of a right linear map `F` of degree `m` and a right linear map `G` of
degree `n`. Its degree is `p = n + m`. -/
def comp (G : Hom W X f n) (F : Hom V W f m) (h : n + m = p) : Hom V X f p :=
  ⟨G.1.comp F.1, h ▸ G.2.comp F.2⟩

theorem id_apply (z : V.Tensor f) : (Hom.id V f).1 z = z := rfl

theorem comp_apply (G : Hom W X f n) (F : Hom V W f m) (h : n + m = p) (z : V.Tensor f) :
    (comp G F h).1 z = G.1 (F.1 z) := rfl

theorem id_comp (F : Hom V W f m) : comp (Hom.id W f) F (zero_add m) = F := rfl

theorem comp_id (F : Hom V W f m) : comp F (Hom.id V f) (add_zero m) = F := rfl

/-- The composition is associative. -/
theorem comp_assoc (H : Hom X Y f k) (G : Hom W X f n) (F : Hom V W f m) (h : n + m = p)
    (h' : k + p = q) (h'' : k + n = l) (h''' : l + m = q) :
    comp H (comp G F h) h' = comp (comp H G h'') F h''' := rfl

theorem add_comp (G G' : Hom W X f n) (F : Hom V W f m) (h : n + m = p) :
    comp (G + G') F h = comp G F h + comp G' F h := rfl

theorem comp_add (G : Hom W X f n) (F F' : Hom V W f m) (h : n + m = p) :
    comp G (F + F') h = comp G F h + comp G F' h :=
  Subtype.ext (LinearMap.comp_add _ _ _)

theorem smul_comp (c : ℝ) (G : Hom W X f n) (F : Hom V W f m) (h : n + m = p) :
    comp (c • G) F h = c • comp G F h := rfl

theorem comp_smul (c : ℝ) (G : Hom W X f n) (F : Hom V W f m) (h : n + m = p) :
    comp G (c • F) h = c • comp G F h :=
  Subtype.ext (LinearMap.comp_smul _ _ _)

end Hom

end GradedProjective

/-! ### Cohesive modules -/

/-- A cohesive module over the commutative dg algebra `𝓑` with the functions `f : A → B`: a graded
finitely generated projective `A`-module `V` with a flat superconnection `D` on the right module
`V ⊗_A B`, that is, a real linear map of degree one with `D (z · b) = D z · b + (-1) ^ |z| z · d b`
and `D ∘ D = 0`. -/
structure CohesiveModule (f : 𝓑.Functions A) extends GradedProjective.{u, w} A where
  /-- The flat superconnection on `V ⊗_A B`. -/
  connection : Connection (toGradedProjective.tensor f) 𝓑.differential

namespace CohesiveModule

open GradedProjective

/-- The superconnection `D` of a cohesive module as a real linear map. -/
abbrev D (E : CohesiveModule.{u, v, w} f) : E.Tensor f →ₗ[ℝ] E.Tensor f :=
  E.connection.toLinearMap

variable (E E' E'' : CohesiveModule.{u, v, w} f) {k l m n p q : ℤ}

theorem D_mem {i : ℤ} {z : E.Tensor f} (hz : z ∈ (E.tensor f).grade.part i) :
    E.D z ∈ (E.tensor f).grade.part (i + 1) := E.connection.degree hz

/-- The superconnection is flat. -/
theorem D_D (z : E.Tensor f) : E.D (E.D z) = 0 := E.connection.square z

/-- The Leibniz rule for the superconnection. -/
theorem D_act {i : ℤ} {z : E.Tensor f} (hz : z ∈ (E.tensor f).grade.part i) (b : B) :
    E.D ((E.tensor f).act z b) =
      (E.tensor f).act (E.D z) b + koszul i • (E.tensor f).act z (𝓑.d b) :=
  E.connection.leibniz hz b

/-- The superconnection is determined by its values on the elements `x ⊗ 1`. -/
theorem D_tmul {i : ℤ} {x : E.carrier} (hx : x ∈ E.grade.part i) (b : B) :
    E.D (E.tmul f x b) =
      (E.tensor f).act (E.D (E.tmul f x 1)) b + koszul i • E.tmul f x (𝓑.d b) :=
  E.connection.apply_gen hx b

/-- Two superconnections on the same graded module `V` agree if they agree on the elements
`x ⊗ 1`. -/
theorem connection_ext {V : GradedProjective.{u, w} A}
    {D D' : Connection (V.tensor f) 𝓑.differential}
    (h : ∀ x : V, D.toLinearMap (V.tmul f x 1) = D'.toLinearMap (V.tmul f x 1)) : D = D' :=
  Connection.ext_gen_one h

/-! ### The Hom complexes -/

/-- The real vector space `Hom ^ m (E, E')` of the morphisms of degree `m` from `E` to `E'`: the
right `𝓑`-linear maps of degree `m`. -/
abbrev Hom (m : ℤ) : Submodule ℝ (E.Tensor f →ₗ[ℝ] E'.Tensor f) :=
  E.toGradedProjective.Hom E'.toGradedProjective f m

/-- The differential `d F = D' ∘ F - (-1) ^ m F ∘ D` of a morphism `F` of degree `m`. -/
def dHom (h : m + 1 = n) : E.Hom E' m →ₗ[ℝ] E.Hom E' n where
  toFun F := ⟨homD m E.connection E'.connection F.1, h ▸ F.2.homD E.connection E'.connection⟩
  map_add' F G := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    simp only [Submodule.coe_add, homD_apply, LinearMap.add_apply, map_add, smul_add]
    exact add_sub_add_comm _ _ _ _
  map_smul' c F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    simp only [Submodule.coe_smul, homD_apply, LinearMap.smul_apply, map_smul, RingHom.id_apply,
      smul_sub, smul_comm c]

variable {E E' E''}

theorem dHom_val (h : m + 1 = n) (F : E.Hom E' m) :
    (E.dHom E' h F).1 = homD m E.connection E'.connection F.1 := rfl

theorem dHom_apply (h : m + 1 = n) (F : E.Hom E' m) (z : E.Tensor f) :
    (E.dHom E' h F).1 z = E'.D (F.1 z) - koszul m • F.1 (E.D z) := rfl

theorem dHom_sub (h : m + 1 = n) (F G : E.Hom E' m) :
    E.dHom E' h (F - G) = E.dHom E' h F - E.dHom E' h G := map_sub (E.dHom E' h) F G

theorem dHom_dHom (h : m + 1 = n) (h' : n + 1 = p) (F : E.Hom E' m) :
    E.dHom E' h' (E.dHom E' h F) = 0 := by
  subst h
  exact Subtype.ext (homD_square m E.connection E'.connection F.1)

/-- The identity is closed. -/
theorem dHom_id (h : 0 + 1 = n) : E.dHom E h (Hom.id E.toGradedProjective f) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  rw [dHom_apply, koszul_zero, one_smul]
  exact sub_self _

/-- The Leibniz rule for the composition: `d (G ∘ F) = d G ∘ F + (-1) ^ n G ∘ d F` for `G` of
degree `n`. -/
theorem dHom_comp (G : E'.Hom E'' n) (F : E.Hom E' m) (h : n + m = p) (hp : p + 1 = q)
    (hn : n + 1 = k) (hm : m + 1 = l) (h₁ : k + m = q) (h₂ : n + l = q) :
    E.dHom E'' hp (Hom.comp G F h) = Hom.comp (E'.dHom E'' hn G) F h₁ +
      koszul n • Hom.comp G (E.dHom E' hm F) h₂ := by
  subst h
  exact Subtype.ext (homD_comp n m E.connection E'.connection E''.connection G.1 F.1)

variable (E E')

/-- The complex of the morphisms from `E` to `E'`. In degree `m` it is the real vector space
`E.Hom E' m`, and the differential is `d F = D' ∘ F - (-1) ^ m F ∘ D`. -/
@[implicit_reducible]
def homComplex : CochainComplex (ModuleCat.{max w v} ℝ) ℤ where
  X m := ModuleCat.of ℝ (E.Hom E' m)
  d m n := if h : m + 1 = n then ModuleCat.ofHom (E.dHom E' h) else 0
  shape m n h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    change i + 1 = j at hij
    change j + 1 = k at hjk
    rw [dite_eq_left hij, dite_eq_left hjk]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro F
    exact dHom_dHom hij hjk F

/-- The elements of degree `m` of the complex `E.homComplex E'` are the morphisms of degree `m`. -/
def homComplexEquiv (m : ℤ) : (E.homComplex E').X m ≃ₗ[ℝ] E.Hom E' m := LinearEquiv.refl ℝ _

variable {E E'}

theorem homComplex_d (h : m + 1 = n) :
    (E.homComplex E').d m n = ModuleCat.ofHom (E.dHom E' h) := dite_eq_left h

theorem homComplex_d_apply (h : m + 1 = n) (F : E.Hom E' m) :
    (E.homComplex E').d m n F = E.dHom E' h F := by
  rw [homComplex_d h]
  rfl

theorem homComplexEquiv_d (h : m + 1 = n) (F : (E.homComplex E').X m) :
    E.homComplexEquiv E' n ((E.homComplex E').d m n F) =
      E.dHom E' h (E.homComplexEquiv E' m F) := homComplex_d_apply h F

end CohesiveModule

end GlobalResolutions
