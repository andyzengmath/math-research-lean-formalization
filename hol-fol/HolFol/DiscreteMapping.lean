module

public import HolFol.Localization

/-!
# Discrete mapping spaces

Let `X` and `Y` be `L∞`-algebroids, where `X` is zero in all degrees `i ≥ 0` and `Y` is zero in all
degrees `i < -1`. For example, `X` and `Y` can be concentrated in degree `-1`. This is the
homological degree zero before the shift, so `X` and `Y` can be ordinary Lie–Rinehart algebras. We
show that the mapping space from `X` to `Y` is discrete.

* `HolFol.LInfAlgebroidCat.eq_tensor_eval`: every simplex of the mapping space is the constant
  family of its value at a vertex.
* `HolFol.LInfAlgebroidCat.constIsoMapSSet`: the mapping space is isomorphic to the constant
  simplicial set of the morphisms from `X` to `Y`.
* `HolFol.LInfAlgebroidCat.homotopic_iff_eq`: two morphisms which are joined by a finite chain of
  edges of the mapping space are equal.
* `HolFol.LInfAlgebroidCat.isStrict_of_gr_eq_bot`: every morphism from `X` to `Y` is strict.
* `HolFol.LInfAlgebroidCat.IsTrivialFibration.bijective_comp`: the composition with a trivial
  fibration `r : Q → X` is a bijection from the set of morphisms from `X` to `Y` to the set of
  morphisms from `Q` to `Y`.
* `HolFol.LInfAlgebroidCat.bijective_localization_map`: a localization functor at the weak
  equivalences is bijective on the morphisms from `X` to `Y`, if `X` and `Y` are connective
  `L∞`-algebroids over a commutative algebra. The module of `X` is arbitrary.

**The proof.** An `n`-simplex is an `L∞`-morphism `K` over the algebra `Ω` of the polynomial forms
on `Δ^n`. Its value on a word with `r` letters of `X` is an element of `Ω ⊗ Y` of degree at most
`-r`. The algebra `Ω` has no elements of negative degree, so the elements of `Ω ⊗ Y` of degree less
than `-1` are zero. This leaves the words which consist of one letter `x` of degree `-1`. The value
`K x` is a function on the simplex with values in `Y ^ (-1)`. The chain equation says that the
differential of this function is the value of `K` on `d x`, and `d x = 0` because `X ^ 0 = 0`. So
the function is closed, and therefore constant.

**The proof for the localization.** If the module of `X` is projective, then the morphisms from
`L X` to `L Y` are the homotopy classes of the morphisms from `X` to `Y`, and homotopic morphisms
are equal. In general let `r : Q → X` be a projective replacement. It is a trivial fibration, and
`L r` is an isomorphism. A morphism `G` from `Q` to `Y` is strict. It vanishes on the kernel of `r`:
an element of degree `-1` of this kernel is a boundary `d w` with `w` in the kernel, and
`G (d w) = d (G w) = 0` because `Y ^ (-2) = 0`. So `G` factors through `r`.
-/

@[expose] public section

universe v w u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct SimplicialCategory

section Degree

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝓐 : Cdga k A} {𝓑 : Cdga k B}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

/-- If `𝓑` has no elements of negative degree and `𝓦` has no elements of degree less than `b`, then
`𝓑 ⊗ 𝓦` has no elements of degree less than `b`. -/
theorem tensor_gr_eq_bot_of_lt (h𝓑 : 𝓑.IsNonneg) {𝓦 : GrModule 𝓐 W} {b : ℤ}
    (h𝓦 : ∀ i, i < b → 𝓦.gr i = ⊥) {i : ℤ} (hi : i < b) : (𝓦.tensor 𝓑).gr i = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun y hy ↦ (Submodule.mem_bot k).1 <|
    map_mem_of_mem_tmodGr .id ⊥ (fun p q hpq a ha x hx ↦ (Submodule.mem_bot k).2 ?_) hy
  rcases lt_or_ge p 0 with hp | hp
  · rw [h𝓑 p hp, Submodule.mem_bot] at ha
    rw [ha, map_zero, LinearMap.zero_apply, map_zero]
  · rw [h𝓦 q (by lia), Submodule.mem_bot] at hx
    rw [hx, map_zero, map_zero]

end Degree

namespace LInfAlgebroidCat

section Mapping

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {X Y : LInfAlgebroidCat 𝓐}

/-- **Every simplex of the mapping space is constant.** Let `X` be zero in all degrees `i ≥ 0`, and
let `Y` be zero in all degrees `i < -1`. Then every `n`-simplex `K` of the mapping space from `X` to
`Y` is the constant family of its value at an arbitrary vertex `i`. -/
theorem eq_tensor_eval (hX : ∀ i, 0 ≤ i → X.dg.gr i = ⊥) (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥)
    {n : ℕ} (i : Fin (n + 1))
    (K : LInfHom (X.str.tensor (formCdga k n) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k n) Y.str_ι).toPreLInfAlgebroid) :
    K = (K.eval (formVertex k n i)).tensor (formCdga k n) X.str_ι Y.str_ι := by
  have hΩ {m : ℤ} (hm : m < -1) {y : TMod (formCdga k n) Y.dg.toGrModule}
      (hy : y ∈ (Y.dg.tensor (formCdga k n)).gr m) : y = 0 :=
    (Submodule.mem_bot k).1 ((tensor_gr_eq_bot_of_lt (formCdga_isNonneg k n) hY hm).le hy)
  obtain ⟨r, -, hr, -, hrd⟩ := exists_hmap_formHomotopy Y.dg n i
  refine LInfHom.eq_tensor fun c ↦ ?_
  rw [LInfHom.eval_F]
  refine mem_of_word (S := LinearMap.eqLocus
    (K.F ∘ₗ (incS (formCdga k n) X.dg.toGrModule).toLinearMap)
    (tmk (formCdga k n) Y.dg.toGrModule 1 ∘ₗ evalAt (formVertex k n i) Y.dg.toGrModule ∘ₗ
      K.F ∘ₗ (incS (formCdga k n) X.dg.toGrModule).toLinearMap)) (fun l c hc ↦ ?_) c
  change K.F (incS (formCdga k n) X.dg.toGrModule c) = tmk (formCdga k n) Y.dg.toGrModule 1
    (evalAt (formVertex k n i) Y.dg.toGrModule (K.F (incS (formCdga k n) X.dg.toGrModule c)))
  have h₀ (h : K.F (incS (formCdga k n) X.dg.toGrModule c) = 0) :
      K.F (incS (formCdga k n) X.dg.toGrModule c) = tmk (formCdga k n) Y.dg.toGrModule 1
        (evalAt (formVertex k n i) Y.dg.toGrModule
          (K.F (incS (formCdga k n) X.dg.toGrModule c))) := by
    rw [h, map_zero, map_zero]
  have hK : K.F (incS (formCdga k n) X.dg.toGrModule c) ∈
      (Y.dg.tensor (formCdga k n)).gr l.sum := by
    have h := K.isHomog_F _ _ (map_mem_wt (tmk (formCdga k n) X.dg.toGrModule 1)
      (fun _ _ ↦ tmk_one_mem) (fun i ↦ i) (hc.mem_wt fun i ↦ i))
    rwa [add_zero, List.map_id'] at h
  rcases eq_zero_or_sum_le_of_word hX hc with rfl | hl
  · exact h₀ (by rw [map_zero, map_zero])
  by_cases hl' : l.sum < -1
  · exact h₀ (hΩ hl' hK)
  cases hc with
  | one => exact h₀ (by rw [map_one, K.F_one])
  | @cons j x hx l c hc =>
    rw [List.length_cons] at hl
    have hl₀ : l.length = 0 := by lia
    obtain rfl := List.eq_nil_of_length_eq_zero hl₀
    cases hc with
    | one =>
      have hj : j = -1 := by
        rw [List.sum_singleton] at hl'
        rw [List.sum_singleton, List.length_nil] at hl
        lia
      subst hj
      have hd : X.dg.d x = 0 := by
        have h := X.dg.d_mem hx
        rwa [neg_add_cancel, hX 0 le_rfl, Submodule.mem_bot] at h
      rw [List.sum_singleton] at hK
      rw [mul_one, ParamExt.incS_ι] at hK ⊢
      have hz : (Y.dg.tensor (formCdga k n)).d
          (K.F (ι _ (tmk (formCdga k n) X.dg.toGrModule 1 x))) = 0 := by
        refine (K.map_d_letter (X.str.tensor_spec _ X.str_ι).1 (Y.str.tensor_spec _ Y.str_ι).1
          _).symm.trans ?_
        rw [tensor_d_tmk_one, hd, map_zero, map_zero]
      have h := hrd (K.F (ι _ (tmk (formCdga k n) X.dg.toGrModule 1 x)))
      rw [hz, map_zero, add_zero, hΩ (by lia) (hr _ _ hK), map_zero] at h
      exact (sub_eq_zero.1 h.symm)

/-- Under the assumptions of `HolFol.LInfAlgebroidCat.eq_tensor_eval`, every simplex `K` of the
mapping space from `X` to `Y` is the constant family of exactly one morphism from `X` to `Y`. -/
theorem existsUnique_eq_tensor (hX : ∀ i, 0 ≤ i → X.dg.gr i = ⊥)
    (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥) {n : ℕ}
    (K : LInfHom (X.str.tensor (formCdga k n) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k n) Y.str_ι).toPreLInfAlgebroid) :
    ∃! F : X ⟶ Y, K = LInfHom.tensor (formCdga k n) X.str_ι Y.str_ι F :=
  ⟨K.eval (formVertex k n 0), eq_tensor_eval hX hY 0 K, fun F hF ↦ by
    rw [hF]
    exact (LInfHom.eval_tensor F _).symm⟩

/-- **A discrete mapping space.** Let `X` be zero in all degrees `i ≥ 0`, and let `Y` be zero in all
degrees `i < -1`. Then the mapping space from `X` to `Y` is isomorphic to the constant simplicial
set of the morphisms from `X` to `Y`. The isomorphism sends a morphism `F` in every simplicial
degree to the constant family of `F`. -/
noncomputable def constIsoMapSSet (hX : ∀ i, 0 ≤ i → X.dg.gr i = ⊥)
    (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥) :
    (SimplicialObject.const (Type u)).obj (X ⟶ Y) ≅ sHom X Y :=
  NatIso.ofComponents (fun a ↦ (Equiv.ofBijective
    (fun F : X ⟶ Y ↦ LInfHom.tensor (formCdga k a.unop.len) X.str_ι Y.str_ι F)
    ⟨fun F G h ↦ (LInfHom.eval_tensor F (formVertex k _ 0)).symm.trans
      ((congrArg (LInfHom.eval (formVertex k _ 0)) h).trans (LInfHom.eval_tensor G _)),
      fun K ↦ ⟨LInfHom.eval (formVertex k _ 0) K, (eq_tensor_eval hX hY 0 K).symm⟩⟩).toIso)
    fun f ↦ ConcreteCategory.hom_ext _ _ fun F ↦
      (LInfHom.tensor_map (formCdga k _) X.str_ι Y.str_ι F (formPullback k f.unop)).symm

/-- The isomorphism from the constant simplicial set to the mapping space sends `F` to the constant
families of `F`. -/
theorem constIsoMapSSet_hom_app (hX : ∀ i, 0 ≤ i → X.dg.gr i = ⊥)
    (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥) (a : SimplexCategoryᵒᵖ) (F : X ⟶ Y) :
    (constIsoMapSSet hX hY).hom.app a F =
      LInfHom.tensor (formCdga k a.unop.len) X.str_ι Y.str_ι F := rfl

/-- Under the assumptions of `HolFol.LInfAlgebroidCat.eq_tensor_eval`, the two end points of an edge
of the mapping space from `X` to `Y` are equal. -/
theorem nonempty_edge_iff_eq (hX : ∀ i, 0 ≤ i → X.dg.gr i = ⊥)
    (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥) {F G : X ⟶ Y} :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) ↔ F = G := by
  refine nonempty_edge_iff.trans ⟨?_, ?_⟩
  · rintro ⟨K, rfl, rfl⟩
    rw [eq_tensor_eval hX hY 0 K]
    exact (LInfHom.eval_tensor _ _).trans (LInfHom.eval_tensor _ _).symm
  · rintro rfl
    exact ⟨LInfHom.tensor (formCdga k 1) X.str_ι Y.str_ι F, LInfHom.eval_tensor F _,
      LInfHom.eval_tensor F _⟩

/-- **Homotopic morphisms are equal.** Let `X` be zero in all degrees `i ≥ 0`, and let `Y` be zero
in all degrees `i < -1`. If two morphisms from `X` to `Y` are joined by a finite chain of edges of
the mapping space, then they are equal. -/
theorem homotopic_iff_eq (hX : ∀ i, 0 ≤ i → X.dg.gr i = ⊥) (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥)
    {F G : X ⟶ Y} : Homotopic F G ↔ F = G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Homotopic.refl F⟩
  induction h with
  | rel F G h => exact (nonempty_edge_iff_eq hX hY).1 h
  | refl F => rfl
  | symm F G _ h => exact h.symm
  | trans F G K _ _ h h' => exact h.trans h'

/-- Let `X` be zero in all degrees `i ≥ 0`, and let `Y` be zero in all degrees `i < -1`. Then every
morphism from `X` to `Y` is strict: its value on a word with `r ≥ 2` letters has degree at most
`-r`, and so it is zero. -/
theorem isStrict_of_gr_eq_bot (hX : ∀ i, 0 ≤ i → X.dg.gr i = ⊥)
    (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥) (F : X ⟶ Y) : IsStrict F := by
  refine isStrict_iff.2 (mem_of_word (S := LinearMap.eqLocus F.F
    (F.F ∘ₗ ι X.dg.gr ∘ₗ letter X.dg.gr)) fun l c hc ↦ ?_)
  change F.F c = F.F (ι X.dg.gr (letter X.dg.gr c))
  rcases eq_zero_or_sum_le_of_word hX hc with rfl | hl
  · rw [map_zero, map_zero, map_zero, map_zero]
  cases hc with
  | one => rw [letter_one, map_zero, map_zero, F.F_one]
  | @cons i x hx l c hc =>
    cases hc with
    | one => rw [mul_one, letter_ι]
    | @cons j y hy l c hc =>
      have h := F.isHomog_F _ _ (((hc.cons hy).cons hx).mem_wt fun i ↦ i)
      rw [add_zero, List.map_id'] at h
      rw [letter_ι_mul, counit_ι_mul, zero_smul, map_zero, map_zero]
      rw [List.length_cons, List.length_cons] at hl
      exact (Submodule.mem_bot k).1 ((hY _ (by lia)).le h)

end Mapping

section Localization

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- **Morphisms to an algebroid in degree `-1` factor through trivial fibrations.** Let `Q` be zero
in all degrees `i ≥ 0`, let `Y` be zero in all degrees `i < -1`, and let `r : Q → X` be a trivial
fibration. Then `F ↦ F ∘ r` is a bijection from the set of morphisms from `X` to `Y` to the set of
morphisms from `Q` to `Y`. -/
theorem IsTrivialFibration.bijective_comp {Q X Y : LInfAlgebroidCat (Cdga.ofComm k A)}
    (hQ : ∀ i, 0 ≤ i → Q.dg.gr i = ⊥) (hY : ∀ i, i < -1 → Y.dg.gr i = ⊥) {r : Q ⟶ X}
    (hr : IsTrivialFibration r) : Function.Bijective fun F : X ⟶ Y ↦ r ≫ F := by
  have := hr.isStrict.epi hr.surjective
  refine ⟨fun F G h ↦ (cancel_epi r).1 h, fun G ↦ ?_⟩
  -- the kernel of `r` is contained in the kernel of `G`
  have key (i : ℤ) (x : Q.carrier) (hx : x ∈ Q.dg.gr i) (hx₀ : r.linearPart x = 0) :
      G.linearPart x = 0 := by
    rcases lt_trichotomy i (-1) with hi | rfl | hi
    · exact (Submodule.mem_bot k).1 ((hY i hi).le (G.linearPart_mem i x hx))
    · have hdx := Q.dg.d_mem hx
      rw [neg_add_cancel, hQ 0 le_rfl, Submodule.mem_bot] at hdx
      obtain ⟨w, hw, -, rfl⟩ := hr.exists_d_eq _ x hx hx₀ hdx
      rw [G.linearPart_d Q.str_ι Y.str_ι,
        (Submodule.mem_bot k).1 ((hY _ (by lia)).le (G.linearPart_mem _ w hw)), map_zero]
    · rw [hQ i (by lia), Submodule.mem_bot] at hx
      rw [hx, map_zero]
  obtain ⟨F, -, hF⟩ := hr.isStrict.exists_comp_eq hr.surjective (isStrict_of_gr_eq_bot hQ hY G)
    fun x hx ↦ (decompose Y.dg.gr).injective <| DFinsupp.ext fun i ↦ Subtype.ext <| by
      rw [← map_decompose_of_homog G.linearPart_mem, key i _ (decompose Q.dg.gr x i).2,
        decompose_zero]
      · rfl
      · rw [map_decompose_of_homog r.linearPart_mem, hx, decompose_zero]
        rfl
  exact ⟨F, hF⟩

/-- **The localization is bijective on the morphisms to an algebroid in degree `-1`.** Let `X` and
`Y` be connective `L∞`-algebroids over the commutative algebra `A`, and let `Y` be zero in all
degrees `i < -1`. Let `L` be a localization functor of the category of the connective
`L∞`-algebroids over `A` at the weak equivalences. Then `F ↦ L F` is a bijection from the set of
morphisms from `X` to `Y` to the set of morphisms from `L X` to `L Y`. The module of `X` is
arbitrary. -/
theorem bijective_localization_map {D : Type w} [Category.{v} D] (L : ConnectiveAlgebroid k A ⥤ D)
    [L.IsLocalization (weakEquivalences k A)] {X Y : ConnectiveAlgebroid k A}
    (hY : ∀ i, i < -1 → Y.obj.dg.gr i = ⊥) :
    Function.Bijective (L.map : (X ⟶ Y) → (L.obj X ⟶ L.obj Y)) := by
  -- a projective replacement `r : Q → X`
  obtain ⟨Q, p, hp, hQ, hQ', hp', -, hw⟩ := exists_projectiveReplacement X.obj X.property
  let Q' : ConnectiveAlgebroid k A := ⟨Q, hQ⟩
  let r : Q' ⟶ X := ObjectProperty.homMk hp.toLInfHom
  have hr : IsTrivialFibration r.hom := isTrivialFibration_iff.2 ⟨⟨p, hp, rfl⟩, fun y ↦ by
    obtain ⟨x, rfl⟩ := hp' y
    exact ⟨x, congrArg p (letter_ι (𝒲 := Q.dg.gr) x)⟩, hw⟩
  have hL : IsIso (L.map r) := Localization.inverts L (weakEquivalences k A) r hw
  have hc := hr.bijective_comp hQ hY
  -- morphisms from `Q` to `Y` with the same image are equal
  have hQY (F G : Q' ⟶ Y) (h : L.map F = L.map G) : F = G := ObjectProperty.hom_ext _ <|
    (homotopic_iff_eq hQ hY).1 ((localization_map_eq_iff L F G).1 h)
  refine ⟨fun F G h ↦ ObjectProperty.hom_ext _ <| hc.1 <| congrArg (·.hom) <|
    hQY (r ≫ F) (r ≫ G) (by rw [Functor.map_comp, Functor.map_comp, h]), fun φ ↦ ?_⟩
  obtain ⟨G, hG⟩ := localization_map_surjective L (X := Q') (L.map r ≫ φ)
  obtain ⟨F, hF⟩ := hc.2 G.hom
  refine ⟨ObjectProperty.homMk F, (cancel_epi (L.map r)).1 (.trans ?_ hG)⟩
  rw [← Functor.map_comp]
  exact congrArg L.map (ObjectProperty.hom_ext _ hF)

end Localization

end LInfAlgebroidCat

end HolFol
