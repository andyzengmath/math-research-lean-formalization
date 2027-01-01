module

public import HolFol.HomotopyLifting

/-!
# Strict morphisms and the strict mapping path object

Let `A` be a commutative algebra over a field `k` of characteristic zero. An `L∞`-morphism of
`L∞`-algebroids over `A` is **strict** if it is given by an `A`-linear map of degree zero which
commutes with all brackets and with the anchors (`HolFol.LInfAlgebroidCat.IsStrict`). This means
that its Taylor coefficients of arity at least two are zero
(`HolFol.LInfAlgebroidCat.isStrict_iff`).

A surjective strict morphism is an epimorphism (`HolFol.LInfAlgebroidCat.IsStrict.epi`), and each
strict morphism which vanishes on its kernel factors through it
(`HolFol.LInfAlgebroidCat.IsStrict.exists_comp_eq`).

A strict morphism is called a **trivial fibration** if it is surjective and its kernel is acyclic
(`HolFol.LInfAlgebroidCat.IsTrivialFibration`). The trivial fibrations are the strict surjective
quasi-isomorphisms (`HolFol.LInfAlgebroidCat.isTrivialFibration_iff`). The **fibrations of the
connective convention** are the strict morphisms which are surjective in the positive homological
degrees (`HolFol.LInfAlgebroidCat.IsConnectiveFibration`). A morphism to a connective
`L∞`-algebroid is a trivial fibration if and only if it is a fibration of this kind and a weak
equivalence (`HolFol.LInfAlgebroidCat.isTrivialFibration_iff_isConnectiveFibration`).

The main theorems are the following.

* `HolFol.LInfAlgebroidCat.IsTrivialFibration.exists_pullback`: for a trivial fibration
  `u : T' → Y` and a strict morphism `v : T → Y` with connective `T` and `T'` there are a connective
  `P`, a trivial fibration `a : P → T` and a strict morphism `b : P → T'` with `v ∘ a = u ∘ b`. In
  the proof `P` is the pullback of `v` and `u`.
* `HolFol.LInfAlgebroidCat.exists_strict_mappingPath`: let `F : X → Y` be an `L∞`-morphism of
  connective `L∞`-algebroids. There are a connective `L∞`-algebroid `P`, a trivial fibration
  `π : P → X` and a strict morphism `p : P → Y` such that `F ∘ π` is homotopic to `p`. Moreover, let
  `q : Y → Z` be a strict morphism to a connective `L∞`-algebroid for which `q ∘ F` is also strict.
  Then there is a *strict* homotopy from `q ∘ F ∘ π` to `q ∘ p`, that is, a strict morphism from `P`
  to the path object of `Z` with these end points.

The last statement is used in `HolFol.StrictLocalization` for the comparison of the category of
strict morphisms with the category of `L∞`-morphisms. For its proof let `P` be the mapping path
object of `F` (`HolFol.LInfAlgebroidCat.exists_mappingPath`). Its elements are the pairs `(x, v)` of
an element `x` of `X` and a path `v` in `Y` which starts at `F₁ x`, where `F₁` is the first Taylor
coefficient of `F`. The homotopy from `F ∘ π` to `p` is the `L∞`-morphism

`Φ c = v (letter c) + t₀ (F (π c) - F₁ (letter (π c)))`

to the paths in `Y`, where `t₀` is the coordinate of the interval which is one at the start and zero
at the end. The composition of `Φ` with `q` is `q (v (letter c))`, since `q` maps the higher Taylor
coefficients of `F` to those of `q ∘ F`, and these are zero. So this composition is strict. The
paths in `Y` can have nonzero elements of degree zero, and so `P` need not be connective. In the
theorem `P` is replaced by its connective cover, and the projection to `X` is still a trivial
fibration because `X` is connective
(`HolFol.LInfAlgebroidCat.IsTrivialFibration.connectiveCoverι_comp`).
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct SimplicialCategory

namespace LInfAlgebroidCat

/-! ### Strict morphisms -/

section Strict

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {X Y Z : LInfAlgebroidCat 𝓐}

/-- An `L∞`-morphism is **strict** if it is given by a strict morphism of `L∞`-algebroids. This is
an `A`-linear map of degree zero which commutes with all brackets and with the anchors. -/
def IsStrict (F : X ⟶ Y) : Prop :=
  ∃ (p : X.carrier →ₗ[A] Y.carrier)
    (hp : IsStrictHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid p), hp.toLInfHom = F

/-- An `L∞`-morphism is strict if and only if its Taylor coefficients of arity at least two are
zero, that is, its value on `c` is its value on `letter c`, the part of `c` with one letter. -/
theorem isStrict_iff {F : X ⟶ Y} :
    IsStrict F ↔ ∀ c, F.F c = F.F (ι X.dg.gr (letter X.dg.gr c)) := by
  constructor
  · rintro ⟨p, hp, rfl⟩ c
    exact (congrArg p (letter_ι (letter X.dg.gr c))).symm
  · intro h
    exact ⟨F.linearPart, IsStrictHom.of_letter F h, LInfHom.ext (LinearMap.ext fun c ↦ (h c).symm)⟩

/-- The first Taylor coefficient of a strict `L∞`-morphism is a strict morphism. -/
theorem IsStrict.isStrictHom {F : X ⟶ Y} (hF : IsStrict F) :
    IsStrictHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid F.linearPart :=
  .of_letter F (isStrict_iff.1 hF)

/-- A strict `L∞`-morphism is given by its first Taylor coefficient. -/
theorem IsStrict.toLInfHom_eq {F : X ⟶ Y} (hF : IsStrict F) :
    (hF.isStrictHom.toLInfHom : X ⟶ Y) = F :=
  LInfHom.ext (LinearMap.ext fun c ↦ (isStrict_iff.1 hF c).symm)

/-- A strict morphism of `L∞`-algebroids gives a strict `L∞`-morphism. -/
theorem isStrict_toLInfHom {p : X.carrier →ₗ[A] Y.carrier}
    (hp : IsStrictHom X.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid p) :
    IsStrict (hp.toLInfHom : X ⟶ Y) := ⟨p, hp, rfl⟩

/-- The identity is strict. -/
theorem isStrict_id (X : LInfAlgebroidCat 𝓐) : IsStrict (𝟙 X) :=
  ⟨.id, .refl _, rfl⟩

/-- The composition of two strict `L∞`-morphisms is strict. -/
theorem IsStrict.comp {F : X ⟶ Y} {G : Y ⟶ Z} (hF : IsStrict F) (hG : IsStrict G) :
    IsStrict (F ≫ G) := by
  obtain ⟨p, hp, rfl⟩ := hF
  obtain ⟨p', hp', rfl⟩ := hG
  exact ⟨_, hp'.comp hp, IsStrictHom.toLInfHom_comp hp' hp⟩

/-- The values of the composition with a strict `L∞`-morphism. -/
theorem IsStrict.comp_F {G : Y ⟶ Z} (hG : IsStrict G) (F : X ⟶ Y) (c : GSym X.dg.gr) :
    (F ≫ G).F c = G.linearPart (F.F c) := by
  refine (isStrict_iff.1 hG (expo F.F c)).trans ?_
  rw [letter_expo F.isHomog_F F.F_one]
  rfl

/-- The first Taylor coefficient of a composition. -/
theorem linearPart_comp {F : X ⟶ Y} {G : Y ⟶ Z} (x : X.carrier) :
    (F ≫ G).linearPart x = G.linearPart (F.linearPart x) :=
  LinearMap.congr_fun (comp_F_ι F G) x

/-- Let `j` be an injective strict morphism. If `j ∘ F` is strict, then `F` is strict. -/
theorem IsStrict.of_comp_injective {F : X ⟶ Y} {j : Y.carrier →ₗ[A] Z.carrier}
    (hj : IsStrictHom Y.str.toPreLInfAlgebroid Z.str.toPreLInfAlgebroid j)
    (hj' : Function.Injective j) (h : IsStrict (F ≫ (hj.toLInfHom : Y ⟶ Z))) : IsStrict F :=
  isStrict_iff.2 fun c ↦ hj' <| (LInfHom.toLInfHom_comp_F hj F c).symm.trans <|
    (isStrict_iff.1 h c).trans (LInfHom.toLInfHom_comp_F hj F _)

/-- **Surjective strict morphisms are epimorphisms.** Let `r : X → Y` be a strict morphism which is
surjective. If `F ∘ r = G ∘ r` for `L∞`-morphisms `F` and `G` from `Y` to `Z`, then `F = G`. -/
theorem IsStrict.epi {r : X ⟶ Y} (hr : IsStrict r) (hr' : Function.Surjective r.linearPart) :
    Epi r where
  left_cancellation {Z} F G h := LInfHom.ext <| LinearMap.ext fun c ↦ by
    have hm := hr.isStrictHom.map_mem
    obtain ⟨c, rfl⟩ := GSym.map_surjective_of_gr hm (exists_mem_gr_of_surjective hm hr') c
    have e : expo r.F c = GSym.map (r.linearPart.restrictScalars k) hm c :=
      (congrArg (fun F : X ⟶ Y ↦ expo F.F c) hr.toLInfHom_eq).symm.trans (expo_comp_letter _ hm c)
    rw [← e]
    exact congrArg (fun F : X ⟶ Z ↦ F.F c) h

/-- **The factorization through a surjective strict morphism.** Let `r : X → Y` and `G : X → Z` be
strict morphisms. Let `r` be surjective, and let `G` vanish on the kernel of `r`. Then there is a
strict morphism `F : Y → Z` with `F ∘ r = G`. By `HolFol.LInfAlgebroidCat.IsStrict.epi` there is no
other `L∞`-morphism with this property. -/
theorem IsStrict.exists_comp_eq {r : X ⟶ Y} (hr : IsStrict r)
    (hr' : Function.Surjective r.linearPart) {G : X ⟶ Z} (hG : IsStrict G)
    (h : ∀ x, r.linearPart x = 0 → G.linearPart x = 0) : ∃ F : Y ⟶ Z, IsStrict F ∧ r ≫ F = G := by
  have hr₁ := hr.isStrictHom
  have hG₁ := hG.isStrictHom
  let f : Y.carrier →ₗ[A] Z.carrier := (LinearMap.ker r.linearPart).liftQ G.linearPart h ∘ₗ
    (r.linearPart.quotKerEquivOfSurjective hr').symm.toLinearMap
  have hf (x : X.carrier) : f (r.linearPart x) = G.linearPart x :=
    congrArg ((LinearMap.ker r.linearPart).liftQ G.linearPart h)
      (r.linearPart.quotKerEquivOfSurjective_symm_apply hr' x)
  have hm (i : ℤ) (y : Y.carrier) (hy : y ∈ Y.dg.gr i) : f.restrictScalars k y ∈ Z.dg.gr i := by
    obtain ⟨x, hx, rfl⟩ := exists_mem_gr_of_surjective hr₁.map_mem hr' i y hy
    exact (congrArg (· ∈ Z.dg.gr i) (hf x)).mpr (hG₁.map_mem i x hx)
  have key (c : GSym X.dg.gr) : GSym.map (f.restrictScalars k) hm
      (GSym.map (r.linearPart.restrictScalars k) hr₁.map_mem c) =
        GSym.map (G.linearPart.restrictScalars k) hG₁.map_mem c := GSym.map_map_of_eq _ _ _ hf c
  have hs := GSym.map_surjective_of_gr hr₁.map_mem (exists_mem_gr_of_surjective hr₁.map_mem hr')
  have hF : IsStrictHom Y.str.toPreLInfAlgebroid Z.str.toPreLInfAlgebroid f := by
    refine ⟨hm, fun c ↦ ?_, fun a c ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := hs c
      rw [key, ← hr₁.map_q, hf, hG₁.map_q]
    · obtain ⟨c, rfl⟩ := hs c
      rw [key, ← hr₁.map_Q, hG₁.map_Q]
  refine ⟨hF.toLInfHom, ⟨f, hF, rfl⟩, LInfHom.ext (LinearMap.ext fun c ↦ ?_)⟩
  refine (LInfHom.toLInfHom_comp_F hF r c).trans ?_
  exact (congrArg f (isStrict_iff.1 hr c)).trans ((hf _).trans (isStrict_iff.1 hG c).symm)

end Strict

/-! ### Connective covers, constant families and strict morphisms -/

section Families

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y Z : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- The inclusion of the connective cover is strict. -/
theorem isStrict_connectiveCoverι (X : LInfAlgebroidCat (Cdga.ofComm k A)) :
    IsStrict X.connectiveCoverι := ⟨_, _, rfl⟩

/-- The lift of a strict morphism to the connective cover is strict. -/
theorem IsConnective.isStrict_lift (hX : X.IsConnective) {F : X ⟶ Y} (hF : IsStrict F) :
    IsStrict (hX.lift F) :=
  IsStrict.of_comp_injective (Y.str.isStrictHom_connSub_subtype Y.str_ι) Subtype.val_injective
    ((congrArg IsStrict (hX.lift_ι F)).mpr hF)

/-- The start and the end of the paths in the connective path object are strict morphisms. -/
theorem IsConnective.isStrict_pathObjectEval (hY : Y.IsConnective) (i : Fin 2) :
    IsStrict (hY.pathObjectEval i) :=
  (isStrict_connectiveCoverι _).comp ⟨_, _, rfl⟩

/-- **The constant families.** There is a strict morphism from `Y` to the families `Y ⊠ 𝓑` with
constant anchor whose value at every point of the parameters is the identity. -/
theorem exists_isStrict_const (h : Y.str.StrictAnchor) {B : Type u} [Ring B] [Algebra k B]
    [Nontrivial B] (𝓑 : Cdga k B) :
    ∃ c : Y ⟶ Y.cotensor h 𝓑, IsStrict c ∧ ∀ ε : 𝓑.Point, c ≫ Y.cotensorEvalHom h ε = 𝟙 Y := by
  obtain ⟨e, he⟩ := exists_cotensorEquiv (X := Y) (Y := Y) (h := h) 𝓑
  have key (c : GSym Y.dg.gr) : Y.cotensorIncl h 𝓑 ((e (.id _)).F c) =
      tmk 𝓑 Y.dg.toGrModule 1 (letter Y.dg.gr c) := (he _ c).trans (letter_map _ c)
  refine ⟨e (.id _), isStrict_iff.2 fun c ↦ Y.cotensorIncl_injective h 𝓑 ?_, fun ε ↦
    LInfHom.ext (LinearMap.ext fun c ↦ ?_)⟩
  · rw [key, key, letter_ι]
  · refine (LInfHom.toLInfHom_comp_F (Y.isStrictHom_cotensorEval h ε) _ c).trans ?_
    rw [cotensorEval_apply, key, evalAt_tmk_one]
    rfl

/-- The constant paths are a strict morphism from a connective `L∞`-algebroid `Y` to its connective
path object. The start and the end of the constant paths are the identity. -/
theorem IsConnective.exists_isStrict_constPath (hY : Y.IsConnective) :
    ∃ c : Y ⟶ hY.pathObject, IsStrict c ∧ ∀ i, c ≫ hY.pathObjectEval i = 𝟙 Y := by
  obtain ⟨c, hc, hc'⟩ := exists_isStrict_const hY.strictAnchor (formCdga k 1)
  exact ⟨hY.lift c, hY.isStrict_lift hc, fun i ↦ by
    rw [pathObjectEval, hY.lift_ι_assoc]
    exact hc' _⟩

/-- **The composition of a family with a strict morphism.** Let `q : Y → Z` be a strict morphism
with the linear map `q₁`. For an `L∞`-morphism `Φ` from `X` to the families in `Y` there is the
`L∞`-morphism `c ↦ (1 ⊗ q₁) (Φ c)` from `X` to the families in `Z`. Its value at a point of the
parameters is the composition of `q` with the value of `Φ`. -/
theorem exists_cotensor_comp (hY : Y.str.StrictAnchor) (hZ : Z.str.StrictAnchor) {q : Y ⟶ Z}
    (hq : IsStrict q) {B : Type u} [Ring B] [Algebra k B] [Nontrivial B] {𝓑 : Cdga k B}
    (Φ : X ⟶ Y.cotensor hY 𝓑) :
    ∃ Ψ : X ⟶ Z.cotensor hZ 𝓑,
      (∀ c, Z.cotensorIncl hZ 𝓑 (Ψ.F c) =
        lmap 𝓑 (𝓜 := Z.dg.toGrModule) q.linearPart (Y.cotensorIncl hY 𝓑 (Φ.F c))) ∧
      ∀ ε : 𝓑.Point, Ψ ≫ Z.cotensorEvalHom hZ ε = (Φ ≫ Y.cotensorEvalHom hY ε) ≫ q := by
  obtain ⟨e, he⟩ := exists_cotensorEquiv (X := X) (Y := Y) (h := hY) 𝓑
  obtain ⟨e', he'⟩ := exists_cotensorEquiv (X := X) (Y := Z) (h := hZ) 𝓑
  have hq' := hq.isStrictHom.tensor 𝓑 Y.str_ι Z.str_ι
  have key (c : GSym X.dg.gr) : Z.cotensorIncl hZ 𝓑 ((e' (hq'.toLInfHom.comp (e.symm Φ))).F c) =
      lmap 𝓑 (𝓜 := Z.dg.toGrModule) q.linearPart (Y.cotensorIncl hY 𝓑 (Φ.F c)) := by
    rw [he', LInfHom.toLInfHom_comp_F, ← he, Equiv.apply_symm_apply]
  refine ⟨e' (hq'.toLInfHom.comp (e.symm Φ)), key, fun ε ↦
    LInfHom.ext (LinearMap.ext fun c ↦ ?_)⟩
  refine (LInfHom.toLInfHom_comp_F (Z.isStrictHom_cotensorEval hZ ε) _ c).trans ?_
  rw [cotensorEval_apply, key, evalAt_lmap]
  exact ((hq.comp_F _ c).trans (congrArg q.linearPart
    (LInfHom.toLInfHom_comp_F (Y.isStrictHom_cotensorEval hY ε) Φ c))).symm

end Families

/-! ### Trivial fibrations -/

section Fibrations

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- A **trivial fibration** is a strict morphism which is surjective and whose kernel is acyclic. By
`HolFol.LInfAlgebroidCat.isTrivialFibration_iff` this is a strict surjective quasi-isomorphism. -/
structure IsTrivialFibration (F : X ⟶ Y) : Prop where
  /-- The `L∞`-morphism is strict. -/
  isStrict : IsStrict F
  /-- The underlying linear map is surjective. -/
  surjective : Function.Surjective F.linearPart
  /-- Every homogeneous cycle in the kernel is the boundary of a homogeneous element of the
  kernel. -/
  exists_d_eq : ∀ m, ∀ x ∈ X.dg.gr m, F.linearPart x = 0 → X.dg.d x = 0 →
    ∃ y ∈ X.dg.gr (m - 1), F.linearPart y = 0 ∧ X.dg.d y = x

/-- A trivial fibration is a weak equivalence. -/
theorem IsTrivialFibration.isWeakEquiv {F : X ⟶ Y} (h : IsTrivialFibration F) :
    IsWeakEquiv F := by
  have hF := h.isStrict.isStrictHom
  have hd := hF.map_d X.str_ι Y.str_ι
  obtain ⟨𝓝, h𝓝⟩ := exists_isAcyclicKernel_of_map_d X.dg (p := F.linearPart)
    (fun x hx ↦ by rw [hd, hx, map_zero]) h.exists_d_eq
  rw [← h.isStrict.toLInfHom_eq]
  exact isWeakEquiv_toLInfHom hF (h𝓝.isQuasiIso hF.map_mem h.surjective hd)

/-- The trivial fibrations are the strict surjective quasi-isomorphisms. -/
theorem isTrivialFibration_iff {F : X ⟶ Y} :
    IsTrivialFibration F ↔ IsStrict F ∧ Function.Surjective F.linearPart ∧ IsWeakEquiv F := by
  refine ⟨fun h ↦ ⟨h.isStrict, h.surjective, h.isWeakEquiv⟩, fun ⟨h, hs, hw⟩ ↦
    ⟨h, hs, fun m x hx hx₀ hdx ↦ ?_⟩⟩
  have hd := h.isStrictHom.map_d X.str_ι Y.str_ι
  obtain ⟨y, hy, rfl⟩ := hw.injective m x hx hdx 0 (zero_mem _) (hx₀.trans (map_zero _).symm)
  obtain ⟨z, hz, hdz, y', hy', e⟩ := hw.surjective (m - 1) (F.linearPart y)
    (F.linearPart_mem _ y hy) (by rw [← hd, hx₀])
  obtain ⟨w, hw, rfl⟩ := exists_mem_gr_of_surjective h.isStrictHom.map_mem hs _ y' hy'
  have hdw : X.dg.d w ∈ X.dg.gr (m - 1) := by simpa using X.dg.d_mem hw
  refine ⟨y - z - X.dg.d w, sub_mem (sub_mem hy hz) hdw, ?_, ?_⟩
  · rw [map_sub, map_sub, hd, e]
    exact sub_eq_zero.2 (add_sub_cancel_left _ _)
  · rw [map_sub, map_sub, hdz, X.dg.d_d, sub_zero, sub_zero]

/-- **The fibrations of the connective convention.** A morphism `F : X ⟶ Y` of connective
`L∞`-algebroids is a fibration in the connective convention of Nuiten if it is strict and surjective
in the positive homological degrees. The homological degree `j` is the degree `-(j + 1)` of the
shifted convention, so these are the degrees `i < -1`. There is no condition in the homological
degree `0`. The notion is used for connective `X` and `Y`, but this is not a part of the
structure. -/
structure IsConnectiveFibration (F : X ⟶ Y) : Prop where
  /-- The `L∞`-morphism is strict. -/
  isStrict : IsStrict F
  /-- The underlying linear map is surjective in the positive homological degrees. -/
  exists_eq : ∀ i < -1, ∀ y ∈ Y.dg.gr i, ∃ x ∈ X.dg.gr i, F.linearPart x = y

/-- **The trivial fibrations of the connective convention.** Let `Y` be connective. A morphism
`F : X ⟶ Y` is a fibration in the connective convention and a weak equivalence if and only if it is
a trivial fibration, that is, a strict quasi-isomorphism which is surjective in all degrees. In the
homological degree `0` all elements of `Y` are cycles. So the surjectivity in this degree follows
from the surjectivity on the homology and from the surjectivity in the homological degree `1`. -/
theorem isTrivialFibration_iff_isConnectiveFibration (hY : Y.IsConnective) {F : X ⟶ Y} :
    IsTrivialFibration F ↔ IsConnectiveFibration F ∧ IsWeakEquiv F := by
  refine isTrivialFibration_iff.trans
    ⟨fun ⟨h, hs, hw⟩ ↦ ⟨⟨h, fun i _ ↦ exists_mem_gr_of_surjective hw.map_mem hs i⟩, hw⟩,
      fun ⟨h, hw⟩ ↦ ⟨h.isStrict, fun y ↦ ?_, hw⟩⟩
  induction y using Decomposition.inductionOn Y.dg.gr with
  | zero => exact ⟨0, map_zero _⟩
  | add y y' hy hy' =>
    obtain ⟨x, rfl⟩ := hy
    obtain ⟨x', rfl⟩ := hy'
    exact ⟨x + x', map_add _ _ _⟩
  | @homogeneous i y =>
    obtain ⟨y, hy⟩ := y
    rcases lt_trichotomy i (-1) with hi | rfl | hi
    · obtain ⟨x, -, hx⟩ := h.exists_eq i hi y hy
      exact ⟨x, hx⟩
    · have hdy : Y.dg.d y ∈ Y.dg.gr (-1 + 1) := Y.dg.d_mem hy
      rw [hY.gr_eq_bot _ (by decide), Submodule.mem_bot] at hdy
      obtain ⟨x, -, -, y', hy', e⟩ := hw.surjective _ y hy hdy
      obtain ⟨x', -, rfl⟩ := h.exists_eq _ (by decide) y' hy'
      refine ⟨x + X.dg.d x', ?_⟩
      rw [map_add, h.isStrict.isStrictHom.map_d X.str_ι Y.str_ι]
      exact e.symm
    · exact ⟨0, (map_zero _).trans ((Submodule.mem_bot k).1 ((hY.gr_eq_bot i hi).le hy)).symm⟩

/-- **Pullbacks of trivial fibrations.** Let `v : T → Y` be a strict morphism and let `u : T' → Y`
be a trivial fibration, where `T` and `T'` are connective. Then there are a connective
`L∞`-algebroid `P` and strict morphisms `a : P → T` and `b : P → T'` with `v ∘ a = u ∘ b` such that
`a` is a trivial fibration. In the proof `P` is the pullback of `v` and `u`. Its universal property
is not part of the statement. -/
theorem IsTrivialFibration.exists_pullback {T T' : LInfAlgebroidCat (Cdga.ofComm k A)}
    (hT : T.IsConnective) (hT' : T'.IsConnective) {v : T ⟶ Y} (hv : IsStrict v)
    {u : T' ⟶ Y} (hu : IsTrivialFibration u) :
    ∃ (P : LInfAlgebroidCat (Cdga.ofComm k A)) (a : P ⟶ T) (b : P ⟶ T'),
      P.IsConnective ∧ IsTrivialFibration a ∧ IsStrict b ∧ a ≫ v = b ≫ u := by
  have hu' := hu.isStrict.isStrictHom
  obtain ⟨s, hs, hπ, Φ, hΦ, heΦ⟩ := LInfAlgebroid.exists_pullback T.str_ι T'.str_ι Y.str_ι v hu'
    (Ψ := 0) rfl (fun _ _ _ ↦ zero_mem _)
    (fun i a _ x c ↦ by
      rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero]) (fun _ ↦ rfl)
    fun c ↦ (map_zero _).trans (sub_eq_zero.2 (isStrict_iff.1 hv c)).symm
  let P : LInfAlgebroidCat (Cdga.ofComm k A) := ⟨_, _, s, hs⟩
  let a : P ⟶ T := hπ.toLInfHom
  let b : P ⟶ T' := Φ
  have hb (c : GSym P.dg.gr) : b.F c =
      pullbackSnd v.linearPart u.linearPart (letter P.dg.gr c) := (hΦ c).trans (add_zero _)
  have ha (z : P.carrier) : a.linearPart z = pullbackFst v.linearPart u.linearPart z :=
    congrArg (pullbackFst v.linearPart u.linearPart) (letter_ι (𝒲 := P.dg.gr) z)
  refine ⟨P, a, b, fun i hi ↦ ?_, ⟨⟨_, hπ, rfl⟩, fun t ↦ ?_, fun m z hz hz₀ hdz ↦ ?_⟩,
    isStrict_iff.2 fun c ↦ ?_, LInfHom.ext (LinearMap.ext fun c ↦ ?_)⟩
  · exact (Submodule.eq_bot_iff _).2 fun z hz ↦ pullback_ext
      ((Submodule.mem_bot k).1 ((hT i hi).le hz.1)) ((Submodule.mem_bot k).1 ((hT' i hi).le hz.2))
  · obtain ⟨z, hz⟩ := pullbackFst_surjective (f := v.linearPart) hu.surjective t
    exact ⟨z, (ha z).trans hz⟩
  · rw [ha] at hz₀
    obtain ⟨w, hw, hw₀, hdw⟩ := exists_d_eq_of_pullbackFst_eq_zero (𝓨 := Y.dg)
      (hf := v.linearPart_mem) (hfd := v.linearPart_d T.str_ι Y.str_ι) (he := hu'.map_mem)
      (hed := hu'.map_d T'.str_ι Y.str_ι) (hu.exists_d_eq m) hz hz₀ hdz
    exact ⟨w, hw, (ha w).trans hw₀, hdw⟩
  · rw [hb, hb, letter_ι]
  · refine Eq.trans ?_ ((hu.isStrict.comp_F b c).trans (heΦ c)).symm
    exact congrArg v.F (expo_comp_letter _ hπ.map_mem c)

private theorem connectiveCoverι_comp_linearPart (F : X ⟶ Y) (x : X.connectiveCover.carrier) :
    (X.connectiveCoverι ≫ F).linearPart x = F.linearPart x.1 :=
  (linearPart_comp x).trans (congrArg (fun y : X.dg.connSub ↦ F.linearPart y.1)
    (letter_ι (𝒲 := X.connectiveCover.dg.gr) x))

/-- The restriction of a trivial fibration `X → Y` to the connective cover of `X` is a trivial
fibration if `Y` is connective. -/
theorem IsTrivialFibration.connectiveCoverι_comp (hY : Y.IsConnective) {F : X ⟶ Y}
    (hF : IsTrivialFibration F) : IsTrivialFibration (X.connectiveCoverι ≫ F) := by
  have hF' := hF.isStrict.isStrictHom
  have hd := hF'.map_d X.str_ι Y.str_ι
  refine ⟨(isStrict_connectiveCoverι X).comp hF.isStrict, fun y ↦ ?_, fun m x hx hx₀ hdx ↦ ?_⟩
  · induction y using Decomposition.inductionOn Y.dg.gr with
    | zero => exact ⟨0, map_zero _⟩
    | add y y' h h' =>
      obtain ⟨x, rfl⟩ := h
      obtain ⟨x', rfl⟩ := h'
      exact ⟨x + x', map_add _ _ _⟩
    | @homogeneous n y =>
      obtain ⟨y, hy⟩ := y
      rcases le_or_gt 0 n with hn | hn
      · exact ⟨0, (map_zero _).trans ((Submodule.mem_bot k).1 ((hY n hn).le hy)).symm⟩
      obtain ⟨x, hx, rfl⟩ := exists_mem_gr_of_surjective hF'.map_mem hF.surjective n y hy
      obtain rfl | hn' := eq_or_ne n (-1)
      · -- the boundary of `x` is also the boundary of an element `w` of the kernel
        obtain ⟨w, hw, hw₀, hdw⟩ := hF.exists_d_eq (-1 + 1) (X.dg.d x) (X.dg.d_mem hx) (by
          rw [hd]
          exact (Submodule.mem_bot k).1 ((hY _ (by lia)).le (Y.dg.d_mem hy))) (X.dg.d_d x)
        have hw' : w ∈ X.dg.gr (-1) := by simpa using hw
        refine ⟨⟨x - w, DGModule.mem_connSub_of_mem (sub_mem hx hw') (fun h ↦ by lia) fun _ ↦ ?_⟩,
          (connectiveCoverι_comp_linearPart F _).trans ?_⟩
        · rw [map_sub, hdw, sub_self]
        · rw [map_sub, hw₀, sub_zero]
      · exact ⟨⟨x, DGModule.mem_connSub_of_mem hx (fun h ↦ by lia) fun h ↦ absurd h hn'⟩,
          connectiveCoverι_comp_linearPart F _⟩
  · rw [connectiveCoverι_comp_linearPart] at hx₀
    rcases le_or_gt 0 m with hm | hm
    · refine ⟨0, zero_mem _, map_zero _, ?_⟩
      rw [map_zero]
      exact ((Submodule.mem_bot k).1 ((X.isConnective_connectiveCover m hm).le hx)).symm
    · obtain ⟨w, hw, hw₀, hdw⟩ := hF.exists_d_eq m x.1 hx hx₀ (congrArg Subtype.val hdx)
      exact ⟨⟨w, DGModule.mem_connSub_of_mem hw (fun h ↦ by lia) fun h ↦ by lia⟩, hw,
        (connectiveCoverι_comp_linearPart F _).trans hw₀, Subtype.ext hdw⟩

end Fibrations

/-! ### The strict mapping path object -/

section MappingPath

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **The strict mapping path object.** Let `F : X → Y` be an `L∞`-morphism of connective
`L∞`-algebroids over `A`. There are a connective `L∞`-algebroid `P` over `A`, a trivial fibration
`π : P → X` and a strict morphism `p : P → Y` with the following properties. The mapping space from
`P` to `Y` has an edge from `F ∘ π` to `p`. Let `q : Y → Z` be a strict morphism to a connective
`L∞`-algebroid for which `q ∘ F` is also strict. Then there is a strict morphism `w` from `P` to the
connective path object of `Z` which starts at `q ∘ F ∘ π` and ends at `q ∘ p`. -/
theorem exists_strict_mappingPath (hX : X.IsConnective) (hY : Y.IsConnective) (F : X ⟶ Y) :
    ∃ (P : LInfAlgebroidCat (Cdga.ofComm k A)) (π : P ⟶ X) (p : P ⟶ Y),
      P.IsConnective ∧ IsTrivialFibration π ∧ IsStrict p ∧
      Nonempty (SSet.Edge (homEquiv' P Y (π ≫ F)) (homEquiv' P Y p)) ∧
      ∀ {Z : LInfAlgebroidCat (Cdga.ofComm k A)} (hZ : Z.IsConnective) (q : Y ⟶ Z),
        IsStrict q → IsStrict (F ≫ q) → ∃ w : P ⟶ hZ.pathObject, IsStrict w ∧
          w ≫ hZ.pathObjectEval 0 = π ≫ F ≫ q ∧ w ≫ hZ.pathObjectEval 1 = p ≫ q := by
  have hYs := hY.strictAnchor
  have h₀ := Y.isStrictHom_cotensorEval hYs (formVertex k 1 0)
  have h₁ := Y.isStrictHom_cotensorEval hYs (formVertex k 1 1)
  obtain ⟨Ψ, hΨ1, hΨ, hΨ', hΨι, heΨ, heΨ₀, heΨ₁⟩ := exists_lift_higher hX.strictAnchor hYs F
  obtain ⟨s, hs, hπ, Φ, hΦ, heΦ⟩ := LInfAlgebroid.exists_pullback X.str_ι
    (Y.paths hYs).str_ι Y.str_ι F h₀ hΨ1 hΨ hΨ' hΨι heΨ₀
  -- the mapping path object, its projection to `X` and the homotopy
  let P₀ : LInfAlgebroidCat (Cdga.ofComm k A) := ⟨_, _, s, hs⟩
  let π₀ : P₀ ⟶ X := hπ.toLInfHom
  let Φ₀ : P₀ ⟶ Y.paths hYs := Φ
  let snd := pullbackSnd F.linearPart (Y.pathEval hYs 0)
  have hΦ₀ (c : GSym P₀.dg.gr) : Φ₀.F c = snd (letter P₀.dg.gr c) +
      Ψ (GSym.map ((pullbackFst F.linearPart (Y.pathEval hYs 0)).restrictScalars k)
        pullbackFst_mem c) := hΦ c
  have hπ₀ (z : P₀.carrier) : π₀.linearPart z = pullbackFst F.linearPart (Y.pathEval hYs 0) z :=
    congrArg (pullbackFst F.linearPart (Y.pathEval hYs 0)) (letter_ι (𝒲 := P₀.dg.gr) z)
  have fib : IsTrivialFibration π₀ := by
    refine ⟨⟨_, hπ, rfl⟩, fun x ↦ ?_, fun m z hz hz₀ hdz ↦ ?_⟩
    · obtain ⟨z, hz⟩ := pullbackFst_surjective (f := F.linearPart)
        (Y.cotensorEval_surjective hYs (formVertex k 1 0)) x
      exact ⟨z, (hπ₀ z).trans hz⟩
    · rw [hπ₀] at hz₀
      obtain ⟨η, hη, hη₀, hηd⟩ := Y.exists_cotensor_contraction hYs 1 0
      obtain ⟨w, hw, hw₀, hdw⟩ := exists_d_eq_of_pullbackFst_eq_zero (𝓨 := Y.dg)
        (hf := F.linearPart_mem) (hfd := F.linearPart_d X.str_ι Y.str_ι) (he := h₀.map_mem)
        (hed := Y.cotensorEval_d hYs _) (fun v hv hv₀ hdv ↦
          ⟨η v, sub_eq_add_neg m 1 ▸ hη m v hv, hη₀ v, by
            have h := hηd v hv₀
            rwa [hdv, map_zero, add_zero] at h⟩) hz hz₀ hdz
      exact ⟨w, hw, (hπ₀ w).trans hw₀, hdw⟩
  -- the start and the end of the homotopy
  have e₀ : Φ₀ ≫ Y.pathEvalHom hYs 0 = π₀ ≫ F := LInfHom.ext (LinearMap.ext fun c ↦ by
    refine (LInfHom.toLInfHom_comp_F h₀ Φ c).trans ((heΦ c).trans ?_)
    exact congrArg F.F (expo_comp_letter _ hπ.map_mem c).symm)
  have e₁ : IsStrict (Φ₀ ≫ Y.pathEvalHom hYs 1) := isStrict_iff.2 fun c ↦ by
    have key (c) : (Φ₀ ≫ Y.pathEvalHom hYs 1).F c =
        Y.pathEval hYs 1 (snd (letter P₀.dg.gr c)) := by
      refine (LInfHom.toLInfHom_comp_F h₁ Φ c).trans ?_
      refine (congrArg (Y.pathEval hYs 1) (hΦ₀ c)).trans ((map_add _ _ _).trans ?_)
      exact (congrArg (_ + ·) (heΨ₁ _)).trans (add_zero _)
    rw [key, key, letter_ι]
  have hP := P₀.isConnective_connectiveCover
  refine ⟨P₀.connectiveCover, P₀.connectiveCoverι ≫ π₀,
    P₀.connectiveCoverι ≫ Φ₀ ≫ Y.pathEvalHom hYs 1, hP, fib.connectiveCoverι_comp hX,
    (isStrict_connectiveCoverι P₀).comp e₁, ?_, fun {Z} hZ q hq hFq ↦ ?_⟩
  · have h := nonempty_edge_of_paths hYs (P₀.connectiveCoverι ≫ Φ₀)
    rwa [Category.assoc, Category.assoc, e₀, ← Category.assoc] at h
  · obtain ⟨Φ', hΦ', hε⟩ := exists_cotensor_comp hYs hZ.strictAnchor hq Φ₀
    -- the higher Taylor coefficients of `F` are in the kernel of `q`
    have hq₀ (c : GSym X.dg.gr) : q.linearPart (F.F c - F.linearPart (letter X.dg.gr c)) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact (hq.comp_F F c).symm.trans ((isStrict_iff.1 hFq c).trans (hq.comp_F F _))
    have key (c : GSym P₀.dg.gr) : Z.cotensorIncl hZ.strictAnchor (formCdga k 1) (Φ'.F c) =
        lmap (formCdga k 1) (𝓜 := Z.dg.toGrModule) q.linearPart
          (Y.cotensorIncl hYs (formCdga k 1) (snd (letter P₀.dg.gr c))) := by
      rw [hΦ', hΦ₀, map_add, map_add, heΨ, lmap_tmk, hq₀, map_zero, add_zero]
    have hΦ's : IsStrict Φ' := isStrict_iff.2 fun c ↦
      Z.cotensorIncl_injective hZ.strictAnchor (formCdga k 1) (by rw [key, key, letter_ι])
    have hw (i : Fin 2) : hP.lift (P₀.connectiveCoverι ≫ Φ') ≫ hZ.pathObjectEval i =
        P₀.connectiveCoverι ≫ (Φ₀ ≫ Y.pathEvalHom hYs i) ≫ q := by
      rw [IsConnective.pathObjectEval, hP.lift_ι_assoc, Category.assoc, hε]
    refine ⟨hP.lift (P₀.connectiveCoverι ≫ Φ'),
      hP.isStrict_lift ((isStrict_connectiveCoverι P₀).comp hΦ's), (hw 0).trans ?_,
      (hw 1).trans ?_⟩
    · rw [e₀, Category.assoc, Category.assoc]
    · rw [Category.assoc, Category.assoc, Category.assoc]

end MappingPath

end LInfAlgebroidCat

end HolFol
