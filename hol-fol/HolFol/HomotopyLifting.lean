module

public import HolFol.KanMapping

/-!
# Lifting of homotopies and path objects

Let `A` be a commutative algebra over a field of characteristic zero. This file contains the facts
on homotopies between `L∞`-morphisms from which the homotopy category of `L∞`-algebroids over `A` is
computed. The source `X` has a projective module in all statements on lifting.

* `HolFol.LInfHom.exists_lift_rel`: a relative version of the lifting theorem for `L∞`-morphisms.
  Let `p : Y → Z` be a strict morphism which is surjective with an acyclic kernel. Let an
  `L∞`-morphism from `X` to `Z` over an algebra `𝓑` of parameters be given, and let `L∞`-morphisms
  `G i` from `X` to `Y` over algebras `𝓑' i` lift its images under homomorphisms `𝓑 → 𝓑' i`. Suppose
  that for every tuple over `𝓑` the values of all `G i` are the images of one element over `𝓑`. Then
  there is a lift over `𝓑` which induces all `G i`.
* `HolFol.LInfAlgebroidCat.exists_edge_lift`: for such a morphism `p` every homotopy from `p ∘ F` to
  `p ∘ G` lifts to a homotopy from `F` to `G`.
* `HolFol.LInfAlgebroidCat.IsWeakEquiv.bijective_comp`: let the degrees of `X` be bounded above, let
  `Y` have no higher anchors, and let `Z` be connective. The composition with a weak equivalence
  `w : Y → Z` is a bijection from the homotopy classes of `L∞`-morphisms from `X` to `Y` to the
  homotopy classes of `L∞`-morphisms from `X` to `Z`.
* `HolFol.LInfAlgebroidCat.IsWeakEquiv.of_comp_right`: the third case of the two-out-of-three
  property of the weak equivalences.
* `HolFol.LInfAlgebroidCat.IsConnective.pathObject`: the connective path object of a connective
  `L∞`-algebroid `Y`, the connective cover of `Y ⊠ Ω (Δ ^ 1)`. For a connective `X` there is a
  homotopy from `F : X → Y` to `G : X → Y` if and only if there is an `L∞`-morphism from `X` to the
  path object which starts at `F` and ends at `G`
  (`HolFol.LInfAlgebroidCat.IsConnective.nonempty_edge_iff`). The start and the end of the paths are
  weak equivalences (`HolFol.LInfAlgebroidCat.IsConnective.isWeakEquiv_pathObjectEval`). The
  constant paths are a common right inverse
  (`HolFol.LInfAlgebroidCat.IsConnective.exists_isStrict_constPath`).
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct SimplicialCategory

/-! ### The relative lifting theorem -/

section Relative

variable {k A B : Type*} [Field k] [CharZero k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable {I : Type*} {B' : I → Type*} [∀ i, Ring (B' i)] [∀ i, Algebra k (B' i)]
  {𝓑' : ∀ i, Cdga k (B' i)}

/-- **Relative lifting of morphisms.** Let `𝓐` and `𝓑` have no nonzero elements of negative degree,
and let the degrees of `𝓑` be bounded. Let `p : s' → ℓ` be a strict morphism which is surjective
with a kernel which is acyclic for a finite filtration, and let `𝓦` be graded projective with
generators in degrees which are bounded above. Let `P : s → ℓ` be an `L∞`-morphism over `𝓑`, and let
`G i : s → s'` be `L∞`-morphisms over `𝓑' i` which lift the images of `P`. Suppose that for every
tuple in `𝓑 ⊗ 𝓦` there is one element of `𝓑 ⊗ 𝓦'` whose image is, for all `i`, the value of `G i` on
the images of the tuple. Then there is an `L∞`-morphism over `𝓑` which lifts `P` and which induces
all `G i`. -/
theorem LInfHom.exists_lift_rel (h𝓐 : 𝓐.IsNonneg) (h𝓑 : 𝓑.IsNonneg)
    (h𝓑' : ∃ K : ℤ, ∀ i, K ≤ i → 𝓑.gr i = ⊥) {𝓦 : DGModule 𝓐 W} (𝓔 : DualBasis 𝓦.toGrModule)
    (h𝓔 : 𝓔.BoundedAbove) {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M} {s : LInfAlgebroid 𝓦.toGrModule}
    {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x} {s' : LInfAlgebroid 𝓦'.toGrModule}
    {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x} {ℓ : LInfAlgebroid 𝓜.toGrModule}
    {hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x} {p : W' →ₗ[A] M}
    (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : Function.Surjective p) {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p 𝓝)
    (φ : ∀ i, CdgaHom 𝓑 (𝓑' i))
    (P : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (ℓ.tensor 𝓑 hℓ).toPreLInfAlgebroid)
    (G : ∀ i, LInfHom (s.tensor (𝓑' i) hs).toPreLInfAlgebroid
      (s'.tensor (𝓑' i) hs').toPreLInfAlgebroid)
    (hP : ∀ i c, lmap (𝓑' i) (𝓜 := 𝓜.toGrModule) p ((G i).F (incS (𝓑' i) 𝓦.toGrModule c)) =
      bmap 𝓜.toGrModule (φ i) (P.F (incS 𝓑 𝓦.toGrModule c)))
    (hG : ∀ z : GSym (𝓦.tensor 𝓑).gr, ∃ y : TMod 𝓑 𝓦'.toGrModule, ∀ i,
      bmap 𝓦'.toGrModule (φ i) y = (G i).F (bmapS 𝓦.toGrModule (φ i) z)) :
    ∃ F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid,
      (∀ z, lmap 𝓑 (𝓜 := 𝓜.toGrModule) p (F.F z) = P.F z) ∧ ∀ i, F.map (φ i) = G i := by
  have hP' (i z) : lmap (𝓑' i) (𝓜 := 𝓜.toGrModule) p ((G i).F (bmapS 𝓦.toGrModule (φ i) z)) =
      bmap 𝓜.toGrModule (φ i) (P.F z) := by
    have e : (hp.tensor (𝓑' i) hs' hℓ).toLInfHom.comp (G i) = P.map (φ i) :=
      LInfHom.ext_incS fun c ↦ by
        rw [LInfHom.toLInfHom_comp_F, hP, ← LInfHom.map_spec, bmapS_incS]
    rw [← LInfHom.map_spec, ← e, LInfHom.toLInfHom_comp_F]
  obtain ⟨S, _, _, _, _, ⟨R⟩⟩ := exists_relQuotient 𝓦'.toGrModule 𝓜.toGrModule p hp.map_mem φ
  have hpB := hp.tensor 𝓑 hs' hℓ
  obtain ⟨sS, h₁, h₂, h₃⟩ := R.exists_lInfAlgebroid hℓ hp.map_mem hp'
    (fun i ↦ s'.tensor (𝓑' i) hs') (fun i ↦ hp.tensor (𝓑' i) hs' hℓ)
    fun z ↦ ⟨(s'.tensor 𝓑 hs').q z, fun i ↦ ((LInfAlgebroid.tensor_bmap (φ i) s' hs').1 z).symm⟩
  obtain ⟨𝓝', h𝓝'⟩ := R.exists_isAcyclicKernel h𝓑 h𝓑' h𝓝
  -- the quotient map is strict
  have hmk : IsStrictHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid sS.toPreLInfAlgebroid R.quo := by
    refine ⟨R.quo_mem, fun c ↦ R.eq_of_pr ?_ fun i ↦ ?_, fun a c ↦ ?_⟩
    · rw [R.pr₀_quo, h₁, hpB.map_q]
      exact congrArg _ (R.map_pr₀_words hp.map_mem hpB.map_mem c).symm
    · rw [R.pr_quo, h₂, ← (LInfAlgebroid.tensor_bmap (φ i) s' hs').1]
      exact congrArg _ (R.map_pr_words i c).symm
    · rw [h₃, hpB.map_Q]
      exact congrArg _ (R.map_pr₀_words hp.map_mem hpB.map_mem c).symm
  -- the morphism to the quotient
  obtain ⟨F, hF₀, hF⟩ := exists_hom_of_projections (pr₀ := R.pr₀.restrictScalars k) (pr := R.pr)
    R.inj (g₀ := P.F) (g := fun i ↦ (G i).F ∘ₗ (bmapS 𝓦.toGrModule (φ i)).toLinearMap) fun z ↦ by
      obtain ⟨y₀, hy₀⟩ := hG z
      obtain ⟨y, hy, hy'⟩ := exists_lmap_eq_bmap_eq (𝓦 := 𝓦'.toGrModule) (𝓜 := 𝓜.toGrModule) hp' φ
        (y₀ := y₀) (m := P.F z) fun i ↦ by rw [hy₀, hP']
      refine ⟨R.quo y, ?_, fun i ↦ ?_⟩
      · rw [LinearMap.restrictScalars_apply, R.pr₀_quo, hy]
      · rw [R.pr_quo, hy', hy₀]
        rfl
  have hF₀' : ∀ z, R.pr₀ (F z) = P.F z := hF₀
  have hF' : ∀ i z, R.pr i (F z) = (G i).F (bmapS 𝓦.toGrModule (φ i) z) := hF
  have hF1 : F 1 = 0 := R.inj _ (by rw [hF₀', P.F_one]) fun i ↦ by rw [hF', map_one, (G i).F_one]
  have hFh : IsHomog (GSym.gr (𝓦.tensor 𝓑).gr) R.gr.gr 0 F := fun i c hc ↦
    mem_gr_of_projections (R.pr₀_mem hp.map_mem) R.pr_mem R.inj
      (by
        rw [LinearMap.restrictScalars_apply, hF₀']
        exact P.isHomog_F i c hc)
      fun l ↦ by
        rw [hF']
        exact (G l).isHomog_F _ _ (map_mem_wt _ _ _ hc)
  have hFl : IsLin (𝓦.tensor 𝓑).toGrModule 0 F := fun i a ha x c ↦ by
    have hl := P.isLin_F ha x c
    rw [zero_mul, Int.negOnePow_zero, one_smul] at hl ⊢
    refine R.eq_of_pr ?_ fun l ↦ ?_
    · rw [R.pr₀.map_smul, hF₀', hF₀', hl]
    · have h : ∀ y, bmapS 𝓦.toGrModule (φ l) (ι (𝓦.tensor 𝓑).gr y * c) =
          ι (𝓦.tensor (𝓑' l)).gr (bmap 𝓦.toGrModule (φ l) y) * bmapS 𝓦.toGrModule (φ l) c :=
        fun y ↦ by
          rw [map_mul]
          exact congrArg (· * _) (map_ι _ _ y)
      have h' := (G l).isLin_F (((φ l).tensor 𝓐).map_mem ha) (bmap 𝓦.toGrModule (φ l) x)
        (bmapS 𝓦.toGrModule (φ l) c)
      rw [zero_mul, Int.negOnePow_zero, one_smul] at h'
      rw [R.pr_smul, hF', hF', h, h, bmap_smul]
      exact h'
  have hE₀ : ∀ c, GSym.map (R.pr₀.restrictScalars k) (R.pr₀_mem hp.map_mem) (expo F c) =
      expo P.F c := fun c ↦ by
    rw [GSym.map_expo hFh hF1, show R.pr₀.restrictScalars k ∘ₗ F = P.F from LinearMap.ext hF₀]
  have hE : ∀ i c, GSym.map (R.pr i) (R.pr_mem i) (expo F c) =
      expo (G i).F (bmapS 𝓦.toGrModule (φ i) c) := fun i c ↦ by
    have e : R.pr i ∘ₗ F = (G i).F ∘ₗ (bmapS 𝓦.toGrModule (φ i)).toLinearMap :=
      LinearMap.ext (hF i)
    rw [GSym.map_expo hFh hF1, e]
    exact (expo_map (bmap_mem (φ i)) (G i).F c).symm
  let P' : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid sS.toPreLInfAlgebroid :=
    { F := F
      F_one := hF1
      isHomog_F := hFh
      isLin_F := hFl
      map_q := fun c ↦ by
        refine R.eq_of_pr ?_ fun i ↦ ?_
        · rw [h₁, hE₀, hF₀']
          exact P.map_q c
        · have e : bmapS 𝓦.toGrModule (φ i) (coder (s.tensor 𝓑 hs).q c) =
              coder (s.tensor (𝓑' i) hs).q (bmapS 𝓦.toGrModule (φ i) c) :=
            map_coder _ (bmap_mem (φ i))
              (fun z ↦ ((LInfAlgebroid.tensor_bmap (φ i) s hs).1 z).symm) c
          rw [h₂, hE, hF', e]
          exact (G i).map_q _
      map_Q := fun a c ↦ by
        rw [h₃, hE₀]
        exact P.map_Q a c }
  obtain ⟨F', hF''⟩ := LInfHom.exists_lift (h𝓑.tensor h𝓐) (𝓔.tensor 𝓑) h𝓔 (s.tensor_spec 𝓑 hs).1
    (s'.tensor_spec 𝓑 hs').1 hmk R.surjective h𝓝' P'
  refine ⟨F', fun z ↦ ?_, fun i ↦ LInfHom.map_eq fun z ↦ ?_⟩
  · rw [← R.pr₀_quo, hF'']
    exact hF₀ z
  · rw [← R.pr_quo, hF'']
    exact (hF i z).symm

end Relative

/-! ### The two-out-of-three property -/

section TwoOutOfThree

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W']
variable {W'' : Type*} [AddCommGroup W''] [Module k W''] [Module A W'']
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓦'' : DGModule 𝓐 W''}

/-- If `g ∘ f` and `f` are quasi-isomorphisms, then so is the chain map `g`. -/
theorem IsQuasiIso.of_comp_right {f : W →ₗ[k] W'} {g : W' →ₗ[k] W''}
    (h : IsQuasiIso 𝓦 𝓦'' (g ∘ₗ f)) (hf : IsQuasiIso 𝓦 𝓦' f)
    (hg : ∀ i, ∀ x ∈ 𝓦'.gr i, g x ∈ 𝓦''.gr i) (hgd : ∀ x, g (𝓦'.d x) = 𝓦''.d (g x)) :
    IsQuasiIso 𝓦' 𝓦'' g := by
  refine ⟨hg, hgd, fun i x' hx' hdx' z hz hxz ↦ ?_, fun i z hz hdz ↦ ?_⟩
  · obtain ⟨x, hx, hdx, y', hy', rfl⟩ := hf.surjective i x' hx' hdx'
    obtain ⟨y, hy, rfl⟩ := h.injective i x hx hdx (z - g y') (sub_mem hz (hg _ _ hy')) (by
      rw [map_sub, ← hxz, map_add, hgd, add_sub_cancel_right, LinearMap.comp_apply])
    exact ⟨f y + y', add_mem (hf.map_mem _ _ hy) hy', by rw [map_add, hf.map_d]⟩
  · obtain ⟨x, hx, hdx, y, hy, rfl⟩ := h.surjective i z hz hdz
    exact ⟨f x, hf.map_mem i x hx, by rw [← hf.map_d, hdx, map_zero], y, hy, rfl⟩

end TwoOutOfThree

namespace LInfAlgebroidCat

section General

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {X Y Z : LInfAlgebroidCat 𝓐}

/-- If `G ∘ F` and `F` are weak equivalences, then so is `G`. -/
theorem IsWeakEquiv.of_comp_right {F : X ⟶ Y} {G : Y ⟶ Z} (h : IsWeakEquiv (F ≫ G))
    (hF : IsWeakEquiv F) : IsWeakEquiv G := by
  rw [IsWeakEquiv, comp_F_ι] at h
  exact IsQuasiIso.of_comp_right h hF G.linearPart_mem (G.map_d_letter Y.str_ι Z.str_ι)

end General

/-! ### Lifting of morphisms and of homotopies -/

section Lifting

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y Z : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **Lifting of morphisms along strict morphisms.** Let the module of `X` be projective with
degrees which are bounded above, and let `p : Y → Z` be a strict morphism which is surjective with
an acyclic kernel. Then every `L∞`-morphism from `X` to `Z` lifts to an `L∞`-morphism from `X` to
`Y`. -/
theorem exists_comp_eq [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) {p : Y.carrier →ₗ[A] Z.carrier}
    (hp : IsStrictHom Y.str.toPreLInfAlgebroid Z.str.toPreLInfAlgebroid p)
    (hp' : Function.Surjective p) {𝓝 : FilModule (Cdga.ofComm k A) Y.carrier}
    (h𝓝 : IsAcyclicKernel Y.dg p 𝓝) (F : X ⟶ Z) :
    ∃ G : X ⟶ Y, G ≫ (hp.toLInfHom : Y ⟶ Z) = F := by
  obtain ⟨𝓔, h𝓔⟩ := exists_dualBasis_of_projective X.dg.toGrModule hX
  obtain ⟨G, hG⟩ := LInfHom.exists_lift (Cdga.isFormAlgebra_ofComm k A).isNonneg 𝓔 ⟨b, h𝓔⟩
    X.str_ι Y.str_ι hp hp' h𝓝 F
  exact ⟨G, LInfHom.ext (LinearMap.ext fun c ↦ (LInfHom.toLInfHom_comp_F hp G c).trans (hG c))⟩

/-- **Lifting of homotopies.** Let the module of `X` be projective with degrees which are bounded
above, and let `p : Y → Z` be a strict morphism which is surjective with an acyclic kernel. Let `F`
and `G` be `L∞`-morphisms from `X` to `Y`, and let `K` be a homotopy from `p ∘ F` to `p ∘ G`, that
is, an `L∞`-morphism over the polynomial forms on the interval with these values at the end points.
Then there is a homotopy `K'` from `F` to `G` with `p ∘ K' = K`. -/
theorem exists_edge_lift [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) {p : Y.carrier →ₗ[A] Z.carrier}
    (hp : IsStrictHom Y.str.toPreLInfAlgebroid Z.str.toPreLInfAlgebroid p)
    (hp' : Function.Surjective p) {𝓝 : FilModule (Cdga.ofComm k A) Y.carrier}
    (h𝓝 : IsAcyclicKernel Y.dg p 𝓝) {F G : X ⟶ Y}
    (K : LInfHom (X.str.tensor (formCdga k 1) X.str_ι).toPreLInfAlgebroid
      (Z.str.tensor (formCdga k 1) Z.str_ι).toPreLInfAlgebroid)
    (hK₀ : K.eval (formVertex k 1 0) = F ≫ (hp.toLInfHom : Y ⟶ Z))
    (hK₁ : K.eval (formVertex k 1 1) = G ≫ (hp.toLInfHom : Y ⟶ Z)) :
    ∃ K' : LInfHom (X.str.tensor (formCdga k 1) X.str_ι).toPreLInfAlgebroid
        (Y.str.tensor (formCdga k 1) Y.str_ι).toPreLInfAlgebroid,
      (∀ z, lmap (formCdga k 1) (𝓜 := Z.dg.toGrModule) p (K'.F z) = K.F z) ∧
      K'.eval (formVertex k 1 0) = F ∧ K'.eval (formVertex k 1 1) = G := by
  obtain ⟨𝓔, h𝓔⟩ := exists_dualBasis_of_projective X.dg.toGrModule hX
  let E : Fin 2 → (X ⟶ Y) := ![F, G]
  have hE (i : Fin 2) : K.eval (formVertex k 1 i) = E i ≫ (hp.toLInfHom : Y ⟶ Z) := by
    fin_cases i
    · exact hK₀
    · exact hK₁
  have hk := bijective_algebraMap_self k
  let E' (i : Fin 2) := LInfHom.baseEquiv (𝓑 := Cdga.ofComm k k) X.str_ι Y.str_ι hk (E i)
  have h₁ (i : Fin 2) (c : GSym X.dg.gr) : lmap (Cdga.ofComm k k) (𝓜 := Z.dg.toGrModule) p
      ((E' i).F (incS (Cdga.ofComm k k) X.dg.toGrModule c)) =
        bmap Z.dg.toGrModule (formVertex k 1 i) (K.F (incS (formCdga k 1) X.dg.toGrModule c)) := by
    rw [LInfHom.baseEquiv_incS, lmap_tmk, ← tmk_one_evalAt, ← LInfHom.eval_F, hE]
    exact congrArg _ (LInfHom.toLInfHom_comp_F hp (E i) c).symm
  have h₂ (z : GSym (X.dg.toGrModule.tensor (formCdga k 1)).gr) :
      ∃ y : TMod (formCdga k 1) Y.dg.toGrModule, ∀ i : Fin 2,
        bmap Y.dg.toGrModule (formVertex k 1 i) y =
          (E' i).F (bmapS X.dg.toGrModule (formVertex k 1 i) z) := by
    choose y hy using fun i : Fin 2 ↦ (bijective_tmk_one (𝓑 := Cdga.ofComm k k) hk
      Y.dg.toGrModule).2 ((E' i).F (bmapS X.dg.toGrModule (formVertex k 1 i) z))
    refine ⟨tmk (formCdga k 1) Y.dg.toGrModule (coordForm k 1 0) (y 0) +
      tmk (formCdga k 1) Y.dg.toGrModule (coordForm k 1 1) (y 1), fun i ↦ (?_ : _ = _).trans (hy i)⟩
    rw [map_add, bmap_tmk, bmap_tmk, formVertex_coordForm, formVertex_coordForm]
    fin_cases i
    · simp
    · simp
  obtain ⟨K', hK, hK'⟩ := LInfHom.exists_lift_rel (hs := X.str_ι) (hs' := Y.str_ι) (hℓ := Z.str_ι)
    (Cdga.isFormAlgebra_ofComm k A).isNonneg (formCdga_isNonneg k 1)
    (formCdga_bounded k (isUnit_iff_ne_zero.2 two_ne_zero) 1) 𝓔 ⟨b, h𝓔⟩ hp hp' h𝓝
    (fun i : Fin 2 ↦ formVertex k 1 i) K E' h₁ h₂
  have hKE (i : Fin 2) : K'.eval (formVertex k 1 i) = E i := by
    rw [LInfHom.eval, hK', Equiv.symm_apply_apply]
  exact ⟨K', hK, hKE 0, hKE 1⟩

/-- **Homotopies and strict morphisms with acyclic kernel.** Let `X`, `p : Y → Z`, `F` and `G` be as
in `HolFol.LInfAlgebroidCat.exists_edge_lift`. If the mapping space from `X` to `Z` has an edge from
`p ∘ F` to `p ∘ G`, then the mapping space from `X` to `Y` has an edge from `F` to `G`. -/
theorem nonempty_edge_of_comp [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) {p : Y.carrier →ₗ[A] Z.carrier}
    (hp : IsStrictHom Y.str.toPreLInfAlgebroid Z.str.toPreLInfAlgebroid p)
    (hp' : Function.Surjective p) {𝓝 : FilModule (Cdga.ofComm k A) Y.carrier}
    (h𝓝 : IsAcyclicKernel Y.dg p 𝓝) {F G : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X Z (F ≫ (hp.toLInfHom : Y ⟶ Z)))
      (homEquiv' X Z (G ≫ (hp.toLInfHom : Y ⟶ Z))))) :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) := by
  obtain ⟨K, hK₀, hK₁⟩ := nonempty_edge_iff.1 h
  obtain ⟨K', -, hK'⟩ := exists_edge_lift hX hp hp' h𝓝 K hK₀ hK₁
  exact nonempty_edge_iff.2 ⟨K', hK'⟩

/-- **Composition with a weak equivalence is injective up to homotopy.** Let the module of `X` be
projective with degrees which are bounded above, let `Y` have no higher anchors, and let `Z` be
connective. Let `w : Y → Z` be a weak equivalence. If `w ∘ F` and `w ∘ G` are homotopic, then `F`
and `G` are homotopic. -/
theorem IsWeakEquiv.homotopic_of_comp [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) (hY : Y.str.StrictAnchor) (hZ : Z.IsConnective)
    {w : Y ⟶ Z} (hw : IsWeakEquiv w) {F G : X ⟶ Y} (h : Homotopic (F ≫ w) (G ≫ w)) :
    Homotopic F G := by
  obtain ⟨P, π, p, hπ, hp, Φ, h₀, h₁, ⟨hπ', 𝓝, h𝓝⟩, hP⟩ := exists_mappingPath hY hZ w
  obtain ⟨hp', 𝓝', h𝓝'⟩ := hP hw
  obtain ⟨F', rfl⟩ := exists_comp_eq hX hπ hπ' h𝓝 F
  obtain ⟨G', rfl⟩ := exists_comp_eq hX hπ hπ' h𝓝 G
  -- the end points of the paths
  have key (H : X ⟶ P) : Homotopic ((H ≫ (hπ.toLInfHom : P ⟶ Y)) ≫ w)
      (H ≫ (hp.toLInfHom : P ⟶ Z)) := by
    have e := nonempty_edge_of_paths hZ.strictAnchor (H ≫ Φ)
    rw [Category.assoc, Category.assoc, h₀, h₁, ← Category.assoc] at e
    exact .of_edge e
  exact (Homotopic.of_edge (nonempty_edge_of_comp hX hp hp' h𝓝'
    ((homotopic_iff_nonempty_edge hX hZ.strictAnchor).1
      ((key F').symm.trans (h.trans (key G')))))).comp_right _

/-- **Composition with a weak equivalence is surjective up to homotopy.** Let `X`, `Y`, `Z` and `w`
be as in `HolFol.LInfAlgebroidCat.IsWeakEquiv.homotopic_of_comp`. Every `L∞`-morphism from `X` to
`Z` is homotopic to `w ∘ F` for an `L∞`-morphism `F` from `X` to `Y`. -/
theorem IsWeakEquiv.exists_homotopic_comp [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) (hY : Y.str.StrictAnchor) (hZ : Z.IsConnective)
    {w : Y ⟶ Z} (hw : IsWeakEquiv w) (G : X ⟶ Z) : ∃ F : X ⟶ Y, Homotopic (F ≫ w) G :=
  let ⟨F, hF, _⟩ := exists_comp_edge hY hZ hX hw G
  ⟨F, .of_edge hF⟩

/-- **Weak equivalences induce bijections on homotopy classes.** Let the module of `X` be projective
with degrees which are bounded above, let `Y` have no higher anchors, and let `Z` be connective. For
example `X`, `Y` and `Z` can be connective. Then the composition with a weak equivalence `w : Y → Z`
is a bijection from the homotopy classes of `L∞`-morphisms from `X` to `Y` to the homotopy classes
of `L∞`-morphisms from `X` to `Z`. -/
theorem IsWeakEquiv.bijective_comp [Module.Projective A X.carrier] {b : ℤ}
    (hX : ∀ i, b < i → X.dg.gr i = ⊥) (hY : Y.str.StrictAnchor) (hZ : Z.IsConnective)
    {w : Y ⟶ Z} (hw : IsWeakEquiv w) :
    Function.Bijective (Quot.map (ra := Homotopic (X := X)) (rb := Homotopic (X := X)) (· ≫ w)
      fun _ _ h ↦ h.comp_right w) := by
  have eqv (T : LInfAlgebroidCat (Cdga.ofComm k A)) :
      Equivalence (Homotopic (X := X) (Y := T)) := ⟨.refl, .symm, .trans⟩
  refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
  · induction a using Quot.ind with | _ F
    induction b using Quot.ind with | _ G
    exact Quot.sound (hw.homotopic_of_comp hX hY hZ ((eqv Z).quot_mk_eq_iff _ _ |>.1 hab))
  · induction c using Quot.ind with | _ G
    obtain ⟨F, hF⟩ := hw.exists_homotopic_comp hX hY hZ G
    exact ⟨Quot.mk _ F, Quot.sound hF⟩

end Lifting

/-! ### The connective path object -/

section Paths

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- The connective path object of a connective `L∞`-algebroid `Y`: the connective cover of the paths
in `Y` with constant anchor. -/
noncomputable abbrev IsConnective.pathObject (hY : Y.IsConnective) :
    LInfAlgebroidCat (Cdga.ofComm k A) := (Y.paths hY.strictAnchor).connectiveCover

/-- The start (`i = 0`) and the end (`i = 1`) of the paths in the connective path object. -/
noncomputable def IsConnective.pathObjectEval (hY : Y.IsConnective) (i : Fin 2) :
    hY.pathObject ⟶ Y :=
  (Y.paths hY.strictAnchor).connectiveCoverι ≫ Y.pathEvalHom hY.strictAnchor i

/-- **Homotopies and the connective path object.** Let `X` and `Y` be connective. The mapping space
from `X` to `Y` has an edge from `F` to `G` if and only if there is an `L∞`-morphism from `X` to the
connective path object of `Y` which starts at `F` and ends at `G`. -/
theorem IsConnective.nonempty_edge_iff (hX : X.IsConnective) (hY : Y.IsConnective) {F G : X ⟶ Y} :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) ↔
      ∃ H : X ⟶ hY.pathObject, H ≫ hY.pathObjectEval 0 = F ∧ H ≫ hY.pathObjectEval 1 = G := by
  rw [nonempty_edge_iff_paths hY.strictAnchor]
  constructor
  · rintro ⟨H, rfl, rfl⟩
    exact ⟨hX.lift H, by rw [pathObjectEval, hX.lift_ι_assoc],
      by rw [pathObjectEval, hX.lift_ι_assoc]⟩
  · rintro ⟨H, rfl, rfl⟩
    exact ⟨H ≫ connectiveCoverι _, Category.assoc _ _ _, Category.assoc _ _ _⟩

omit [CharZero k] in
/-- The constant families are homogeneous if their value is, and they are cycles if their value
is. -/
private theorem exists_constant (h : Y.str.StrictAnchor) {B : Type u} [Ring B] [Algebra k B]
    [Nontrivial B] (𝓑 : Cdga k B) (ε : 𝓑.Point) {m : ℤ} {y : Y.carrier} (hy : y ∈ Y.dg.gr m)
    (hdy : Y.dg.d y = 0) : ∃ z ∈ (Y.cotensor h 𝓑).dg.gr m, (Y.cotensor h 𝓑).dg.d z = 0 ∧
      Y.cotensorEval h ε z = y ∧ (y = 0 → z = 0) := by
  obtain ⟨z, hz⟩ := exists_cotensorIncl_eq_one_tmk h (𝓑 := 𝓑) y
  refine ⟨z, ?_, Y.cotensorIncl_injective h 𝓑 ?_, ?_, fun h₀ ↦ Y.cotensorIncl_injective h 𝓑 ?_⟩
  · change Y.cotensorIncl h 𝓑 z ∈ (Y.dg.tensor 𝓑).gr m
    rw [hz]
    exact tmk_one_mem hy
  · rw [cotensorIncl_d, hz, tensor_d_tmk_one, hdy, map_zero, map_zero]
  · rw [cotensorEval_apply, hz, evalAt_tmk_one]
  · rw [hz, h₀, map_zero, map_zero]

/-- The value at a vertex is a quasi-isomorphism from the forms on the simplex with values in `Y`
and constant anchor to `Y`. -/
theorem isQuasiIso_cotensorEval (h : Y.str.StrictAnchor) (n : ℕ) (i : Fin (n + 1)) :
    IsQuasiIso (Y.cotensor h (formCdga k n)).dg Y.dg
      ((Y.cotensorEval h (formVertex k n i)).restrictScalars k) := by
  have he := Y.isStrictHom_cotensorEval h (formVertex k n i)
  have hd := he.map_d (Y.cotensor h (formCdga k n)).str_ι Y.str_ι
  obtain ⟨η, hη, hη₀, hηd⟩ := Y.exists_cotensor_contraction h n i
  obtain ⟨𝓝, h𝓝⟩ := exists_isAcyclicKernel_of_map_d (Y.cotensor h (formCdga k n)).dg
    (p := Y.cotensorEval h (formVertex k n i)) (fun z hz ↦ by rw [hd, hz, map_zero])
    fun m z hz hz₀ hdz ↦ ⟨η z, sub_eq_add_neg m 1 ▸ hη m z hz, hη₀ z, by
      have e := hηd z hz₀
      rwa [hdz, map_zero, add_zero] at e⟩
  exact h𝓝.isQuasiIso he.map_mem (Y.cotensorEval_surjective h _) hd

/-- **The start and the end of the paths in the connective path object are weak equivalences.** -/
theorem IsConnective.isWeakEquiv_pathObjectEval (hY : Y.IsConnective) (i : Fin 2) :
    IsWeakEquiv (hY.pathObjectEval i) := by
  let h := hY.strictAnchor
  let P := Y.paths h
  have he : IsStrictHom P.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid (Y.pathEval h i) :=
    Y.isStrictHom_cotensorEval h (formVertex k 1 i)
  have hι := P.str.isStrictHom_connSub_subtype P.str_ι
  have hc := he.comp hι
  rw [show hY.pathObjectEval i = (hc.toLInfHom : hY.pathObject ⟶ Y) from
    (IsStrictHom.toLInfHom_comp he hι).symm]
  refine isWeakEquiv_toLInfHom hc ⟨hc.map_mem, hc.map_d P.connectiveCover.str_ι Y.str_ι,
    fun m x hx hdx y' hy' hxy ↦ ?_, fun m y hy hdy ↦ ?_⟩
  · rcases le_or_gt 0 m with hm | hm
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero]
      exact ((Submodule.mem_bot k).1 ((P.isConnective_connectiveCover m hm).le hx)).symm
    · obtain ⟨z, hz, hxz⟩ := (isQuasiIso_cotensorEval h 1 i).injective m x.1 hx
        (congrArg Subtype.val hdx) y' hy' hxy
      exact ⟨⟨z, DGModule.mem_connSub_of_mem hz (fun hm' ↦ by lia) fun hm' ↦ by lia⟩, hz,
        Subtype.ext hxz⟩
  · obtain ⟨z, hz, hdz, hzy, hz₀⟩ := exists_constant h (formCdga k 1) (formVertex k 1 i) hy hdy
    refine ⟨⟨z, DGModule.mem_connSub_of_mem hz (fun hm ↦ hz₀ ?_) fun _ ↦ hdz⟩, hz,
      Subtype.ext hdz, 0, zero_mem _, ?_⟩
    · exact (Submodule.mem_bot k).1 ((hY m hm).le hy)
    · rw [map_zero, add_zero]
      exact hzy.symm

end Paths

end LInfAlgebroidCat

end HolFol
