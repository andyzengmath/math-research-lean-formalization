module

public import HolFol.FormHomotopy
public import HolFol.Pullback
public import HolFol.Points

/-!
# The mapping path object of an `L∞`-morphism

Let `A` be a commutative algebra over a field `k` of characteristic zero, and let `Y` be an
`L∞`-algebroid over `A` without higher anchors. The elements of `Y ⊠ Ω (Δ ^ 1)` are the polynomial
forms `y + dt z` on the interval with values in `Y` whose anchor is constant. We call them the paths
in `Y`. They form an `L∞`-algebroid over `A` (`HolFol.LInfAlgebroidCat.paths`), and their values at
the two end points of the interval are strict morphisms to `Y` (`HolFol.LInfAlgebroidCat.pathEval`,
`HolFol.LInfAlgebroidCat.isStrictHom_cotensorEval`). The `L∞`-morphisms from `X` to the paths in `Y`
correspond to the edges of the mapping space from `X` to `Y`, and the end points of the edge are the
values at the end points of the interval (`HolFol.LInfAlgebroidCat.nonempty_edge_iff_paths`).

A path of degree zero can be different from zero even if `Y` is connective, because `dt` has degree
one. So the paths in `Y` and the mapping path object below are in general not connective.

Let `F : X → Y` be an `L∞`-morphism with the first Taylor coefficient `F₁`, where `Y` is connective
and `X` has no higher anchors. The mapping path object of `F` is the pullback

`P = {(x, v) | v 0 = F₁ x}`

of the pairs of an element `x` of `X` and a path `v` in `Y` which starts at `F₁ x`, with the
differential `d (x, v) = (d x, d v)`. The structure of an `L∞`-algebroid on `P` comes from
`HolFol.LInfAlgebroid.exists_pullback`. For this the higher Taylor coefficients of `F` are lifted to
the paths `Ψ c = t₀ (F c - F₁ (letter c))`, where `t₀` is the coordinate of the interval which is
one at the start and zero at the end (`HolFol.LInfAlgebroidCat.exists_lift_higher`). We prove the
following facts (`HolFol.LInfAlgebroidCat.exists_mappingPath`).

* The projection `π (x, v) = x` and the end point `p (x, v) = v 1` are strict morphisms from `P` to
  `X` and to `Y`.
* There is an `L∞`-morphism from `P` to the paths in `Y` with the values `F ∘ π` and `p` at the end
  points.
* The projection `π` is surjective, and its kernel is acyclic.
* If `F₁` is a quasi-isomorphism, then `p` is surjective, and its kernel is acyclic.

The complexes of paths are contracted to an end point by the integration of forms. This contraction
exists for the families over a simplex of any dimension
(`HolFol.LInfAlgebroidCat.exists_cotensor_contraction`).
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct SimplicialCategory

/-! ### The contraction of the forms with values in a module -/

section Contraction

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]

omit [IsScalarTower k A W] in
/-- The restriction of a form with values in `𝓦` to a vertex, as a constant form. -/
theorem bmap_formMap_const (𝓦 : GrModule 𝓐 W) (m : ℕ) {n : ℕ} (i : Fin (n + 1))
    (y : TMod (formCdga k n) 𝓦) :
    bmap 𝓦 (formMap k fun _ : Fin (m + 1) ↦ i) y =
      tmk (formCdga k m) 𝓦 1 (evalAt (formVertex k n i) 𝓦 y) :=
  LinearMap.congr_fun (f := bmap 𝓦 (formMap k fun _ : Fin (m + 1) ↦ i))
    (g := tmk (formCdga k m) 𝓦 1 ∘ₗ evalAt (formVertex k n i) 𝓦) (tmk_ext_all fun b x ↦ by
      rw [bmap_tmk, formMap_const, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
        LinearMap.comp_apply, evalAt_tmk, map_smul]) y

/-- **The contraction to a vertex for forms with values in a dg module.** It is induced by an
operator `r` on the forms with `r 1 = 0`. It has degree `-1`, its values are zero at the vertex, and
it is a homotopy between the identity and the restriction to the vertex. -/
theorem exists_hmap_formHomotopy [Algebra ℚ k] (𝓦 : DGModule 𝓐 W) (n : ℕ) (i : Fin (n + 1)) :
    ∃ r : Form k n →ₗ[k] Form k n, r 1 = 0 ∧
      IsHomog (𝓦.tensor (formCdga k n)).gr (𝓦.tensor (formCdga k n)).gr (-1)
        (hmap (𝓑 := formCdga k n) (𝓑' := formCdga k n) 𝓦.toGrModule r) ∧
      (∀ y, evalAt (formVertex k n i) 𝓦.toGrModule
        (hmap (𝓑 := formCdga k n) 𝓦.toGrModule r y) = 0) ∧
      ∀ y, (𝓦.tensor (formCdga k n)).d (hmap (𝓑 := formCdga k n) 𝓦.toGrModule r y) +
          hmap 𝓦.toGrModule r ((𝓦.tensor (formCdga k n)).d y) =
        y - tmk (formCdga k n) 𝓦.toGrModule 1 (evalAt (formVertex k n i) 𝓦.toGrModule y) := by
  obtain ⟨r, hr, hr₁, hrv, hrd⟩ := exists_formHomotopy k n i
  refine ⟨r, hr₁, isHomog_hmap 𝓦.toGrModule hr, fun y ↦ ?_, fun y ↦ ?_⟩
  · refine LinearMap.congr_fun (f := evalAt (formVertex k n i) 𝓦.toGrModule ∘ₗ
      hmap (𝓑 := formCdga k n) 𝓦.toGrModule r) (g := 0) (tmk_ext_all fun b x ↦ ?_) y
    have h : (formVertex k n i).toAlgHom (r b) = 0 := (bijective_algebraMap_form_zero k).1 <| by
      rw [algebraMap_formVertex, hrv, map_zero]
    rw [LinearMap.comp_apply, hmap_tmk, evalAt_tmk, h, zero_smul, LinearMap.zero_apply]
  · refine (hmap_d_add (φ := .id (formCdga k n)) (ψ := formMap k fun _ ↦ i) 𝓦 hr hrd y).trans ?_
    rw [bmap_id, bmap_formMap_const]

end Contraction

namespace LInfAlgebroidCat

/-! ### Families with constant anchor and their values -/

section Values

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {B : Type u} [Ring B] [Algebra k B] [Nontrivial B] {𝓑 : Cdga k B}
variable {Y : LInfAlgebroidCat (Cdga.ofComm k A)} (h : Y.str.StrictAnchor)

/-- The differential of `Y ⊠ 𝓑` is the restriction of the differential of `𝓑 ⊗ Y`. -/
theorem cotensorIncl_d (z : (Y.cotensor h 𝓑).carrier) :
    Y.cotensorIncl h 𝓑 ((Y.cotensor h 𝓑).dg.d z) = (Y.dg.tensor 𝓑).d (Y.cotensorIncl h 𝓑 z) := rfl

/-- The constant family with the value `y` belongs to `Y ⊠ 𝓑`. -/
theorem exists_cotensorIncl_eq_one_tmk (y : Y.carrier) :
    ∃ z, Y.cotensorIncl h 𝓑 z = tmk 𝓑 Y.dg.toGrModule 1 y :=
  (Y.mem_range_cotensorIncl h 𝓑).2 ⟨Y.str.anchor y, rfl⟩

/-- If the anchor of `y` is zero, then the family `b ⊗ y` belongs to `Y ⊠ 𝓑` for every parameter
`b`. -/
theorem exists_cotensorIncl_eq_tmk {y : Y.carrier} (hy : Y.str.anchor y = 0) (b : B) :
    ∃ z, Y.cotensorIncl h 𝓑 z = tmk 𝓑 Y.dg.toGrModule b y :=
  (Y.mem_range_cotensorIncl h 𝓑).2 ⟨0, by
    refine (LinearMap.lTensor_tmul _ _ _ _).trans ?_
    rw [LinearMap.restrictScalars_apply, hy, TensorProduct.tmul_zero, TensorProduct.tmul_zero]⟩

variable (Y)

/-- The value of the elements of `Y ⊠ 𝓑` at a point of the algebra `𝓑` of parameters. -/
noncomputable def cotensorEval (ε : 𝓑.Point) : (Y.cotensor h 𝓑).carrier →ₗ[A] Y.carrier where
  toFun z := evalAt ε Y.dg.toGrModule (Y.cotensorIncl h 𝓑 z)
  map_add' z z' := by rw [map_add, map_add]
  map_smul' f z := by rw [cotensorIncl_smul, evalAt_smul, evalHom_tm_one, RingHom.id_apply]

theorem cotensorEval_apply (ε : 𝓑.Point) (z : (Y.cotensor h 𝓑).carrier) :
    Y.cotensorEval h ε z = evalAt ε Y.dg.toGrModule (Y.cotensorIncl h 𝓑 z) := rfl

/-- The value at a point commutes with the differentials. -/
theorem cotensorEval_d (ε : 𝓑.Point) (z : (Y.cotensor h 𝓑).carrier) :
    Y.cotensorEval h ε ((Y.cotensor h 𝓑).dg.d z) = Y.dg.d (Y.cotensorEval h ε z) :=
  evalAt_d ε Y.dg _

/-- The value at a point is surjective, since every element is the value of a constant family. -/
theorem cotensorEval_surjective (ε : 𝓑.Point) : Function.Surjective (Y.cotensorEval h ε) :=
  fun y ↦ by
    obtain ⟨z, hz⟩ := exists_cotensorIncl_eq_one_tmk h (𝓑 := 𝓑) y
    exact ⟨z, by rw [cotensorEval_apply, hz, evalAt_tmk_one]⟩

/-- **The value at a point is a strict morphism** from `Y ⊠ 𝓑` to `Y`. -/
theorem isStrictHom_cotensorEval (ε : 𝓑.Point) :
    IsStrictHom (Y.cotensor h 𝓑).str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid
      (Y.cotensorEval h ε) where
  map_mem i z hz := evalAt_mem ε _ i _ (Y.cotensorIncl_mem h 𝓑 i z hz)
  map_q c := by
    rw [cotensorEval_apply, cotensorIncl_q, ← LInfAlgebroid.eval_q ε Y.str Y.str_ι]
    exact congrArg Y.str.q (GSym.map_map _ _ c)
  map_Q a c := by
    have e := LInfAlgebroid.eval_Q ε Y.str Y.str_ι (tm 𝓑 (Cdga.ofComm k A) 1 a)
      (GSym.map (Y.cotensorIncl h 𝓑) (Y.cotensorIncl_mem h 𝓑) c)
    rw [evalHom_tm_one] at e
    refine .trans ?_ (e.symm.trans (congrArg (Y.str.Q a) (GSym.map_map _ _ c)))
    refine (evalHom_tm_one ε _).symm.trans (congrArg (evalHom ε (Cdga.ofComm k A)).toAlgHom ?_)
    exact LInfAlgebroid.tm_cotensor_Q Y.str_ι (LInfAlgebroid.ofDerivations_q_ι ⊤ fun _ _ _ _ ↦
      Submodule.mem_top) (h.isStrictHom_anchor _ _) a c

variable [CharZero k]

/-- The value at a point as a morphism of `L∞`-algebroids. -/
noncomputable def cotensorEvalHom (ε : 𝓑.Point) : Y.cotensor h 𝓑 ⟶ Y :=
  (Y.isStrictHom_cotensorEval h ε).toLInfHom

/-- **The contraction of the families over a simplex to a vertex.** There is an operator `η` of
degree `-1` on the families over a simplex with constant anchor such that the values of `η z` at the
vertex are zero and `d (η z) + η (d z) = z` for all families `z` with the value zero at the
vertex. -/
theorem exists_cotensor_contraction (n : ℕ) (i : Fin (n + 1)) :
    ∃ η : (Y.cotensor h (formCdga k n)).carrier →ₗ[k] (Y.cotensor h (formCdga k n)).carrier,
      IsHomog (Y.cotensor h (formCdga k n)).dg.gr (Y.cotensor h (formCdga k n)).dg.gr (-1) η ∧
      (∀ z, Y.cotensorEval h (formVertex k n i) (η z) = 0) ∧
      ∀ z, Y.cotensorEval h (formVertex k n i) z = 0 →
        (Y.cotensor h (formCdga k n)).dg.d (η z) + η ((Y.cotensor h (formCdga k n)).dg.d z) =
          z := by
  obtain ⟨r, hr₁, hr, hrv, hrd⟩ := exists_hmap_formHomotopy Y.dg n i
  -- the anchor of the family `r z` is zero, since the anchor of `z` is constant and `r 1 = 0`
  have hex (z) : ∃ w, Y.cotensorIncl h (formCdga k n) w =
      hmap (𝓑 := formCdga k n) Y.dg.toGrModule r (Y.cotensorIncl h (formCdga k n) z) := by
    refine (Y.mem_range_cotensorIncl h (formCdga k n)).2 ⟨0, ?_⟩
    refine (LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
      (LinearMap.rTensor_comp_lTensor _ _ _).symm)
        (Y.cotensorIncl h (formCdga k n) z : Form k n ⊗[k] Y.carrier)).trans ?_
    refine (congrArg (r.rTensor _) (Y.lTensor_anchor_cotensorIncl h (formCdga k n) z)).trans ?_
    rw [LinearMap.rTensor_tmul, hr₁, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  choose f hf using hex
  let η : (Y.cotensor h (formCdga k n)).carrier →ₗ[k] (Y.cotensor h (formCdga k n)).carrier :=
    { toFun := f
      map_add' := fun z z' ↦ Y.cotensorIncl_injective h _ (by simp only [hf, map_add])
      map_smul' := fun c z ↦ Y.cotensorIncl_injective h _ (by
        simp only [hf, map_smul, RingHom.id_apply]) }
  have hη (z) : Y.cotensorIncl h (formCdga k n) (η z) = hmap (𝓑 := formCdga k n) Y.dg.toGrModule r
    (Y.cotensorIncl h (formCdga k n) z) := hf z
  refine ⟨η, fun i z hz ↦ ?_, fun z ↦ ?_, fun z hz ↦ Y.cotensorIncl_injective h _ ?_⟩
  · change Y.cotensorIncl h _ (η z) ∈ (Y.dg.tensor (formCdga k n)).gr (i + -1)
    rw [hη]
    exact hr i _ hz
  · exact (congrArg _ (hη z)).trans (hrv _)
  · rw [map_add, cotensorIncl_d, hη, hη]
    refine (hrd _).trans ?_
    rw [← cotensorEval_apply, hz, map_zero, sub_zero]

end Values

/-! ### Paths -/

section Paths

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X : LInfAlgebroidCat (Cdga.ofComm k A)} (Y : LInfAlgebroidCat (Cdga.ofComm k A))
  (h : Y.str.StrictAnchor)

/-- The `L∞`-algebroid `Y ⊠ Ω (Δ ^ 1)` of the paths in `Y`: the polynomial forms on the interval
with values in `Y` whose anchor is constant. -/
noncomputable abbrev paths : LInfAlgebroidCat (Cdga.ofComm k A) := Y.cotensor h (formCdga k 1)

/-- The value of the paths at the vertex `i` of the interval. The vertex `0` is the start and the
vertex `1` is the end of the paths. -/
noncomputable abbrev pathEval (i : Fin 2) : (Y.paths h).carrier →ₗ[A] Y.carrier :=
  Y.cotensorEval h (formVertex k 1 i)

/-- The value of the paths at a vertex of the interval as a morphism of `L∞`-algebroids. -/
noncomputable abbrev pathEvalHom (i : Fin 2) : Y.paths h ⟶ Y :=
  Y.cotensorEvalHom h (formVertex k 1 i)

variable {Y}

/-- An `L∞`-morphism `H` from `X` to the paths in `Y` gives an edge of the mapping space from the
start of `H` to the end of `H`. -/
theorem nonempty_edge_of_paths (H : X ⟶ Y.paths h) :
    Nonempty (SSet.Edge (homEquiv' X Y (H ≫ Y.pathEvalHom h 0))
      (homEquiv' X Y (H ≫ Y.pathEvalHom h 1))) :=
  nonempty_edge_of_cotensor h H
    (fun c ↦ (LInfHom.toLInfHom_comp_F (Y.isStrictHom_cotensorEval h _) H c).symm)
    fun c ↦ (LInfHom.toLInfHom_comp_F (Y.isStrictHom_cotensorEval h _) H c).symm

/-- **Edges and paths.** The mapping space from `X` to `Y` has an edge from `F` to `G` if and only
if there is an `L∞`-morphism over `A` from `X` to the paths in `Y` which starts at `F` and ends at
`G`. -/
theorem nonempty_edge_iff_paths {F G : X ⟶ Y} :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) ↔
      ∃ H : X ⟶ Y.paths h, H ≫ Y.pathEvalHom h 0 = F ∧ H ≫ Y.pathEvalHom h 1 = G := by
  constructor
  · intro e
    obtain ⟨K, hF, hG⟩ := nonempty_edge_iff.1 e
    obtain ⟨E, hE⟩ := exists_cotensorEquiv (X := X) (Y := Y) (h := h) (formCdga k 1)
    have key (i : Fin 2) : E K ≫ Y.pathEvalHom h i = K.eval (formVertex k 1 i) :=
      LInfHom.ext (LinearMap.ext fun c ↦ by
        rw [LInfHom.eval_F, ← hE]
        exact LInfHom.toLInfHom_comp_F (Y.isStrictHom_cotensorEval h _) (E K) c)
    exact ⟨E K, (key 0).trans hF, (key 1).trans hG⟩
  · rintro ⟨H, rfl, rfl⟩
    exact nonempty_edge_of_paths h H

omit [CharZero k] in
/-- **The paths `tᵢ y`.** Let `tᵢ` be the coordinate of the interval which is one at the vertex `i`
and zero at the other vertex. For the elements `y` of `Y` with zero anchor the path `tᵢ y` belongs
to the paths with constant anchor. It has the value `y` at the vertex `i` and the value zero at the
other vertex. -/
theorem exists_coordPath (i : Fin 2) :
    ∃ g : LinearMap.ker Y.str.anchor →ₗ[A] (Y.paths h).carrier,
      (∀ m (y : LinearMap.ker Y.str.anchor), y.1 ∈ Y.dg.gr m → g y ∈ (Y.paths h).dg.gr m) ∧
      (∀ y : LinearMap.ker Y.str.anchor, Y.cotensorIncl h (formCdga k 1) (g y) =
        tmk (formCdga k 1) Y.dg.toGrModule (coordForm k 1 i) y.1) ∧
      ∀ j (y : LinearMap.ker Y.str.anchor), Y.pathEval h j (g y) = if j = i then y.1 else 0 := by
  choose g hg using fun y : LinearMap.ker Y.str.anchor ↦
    exists_cotensorIncl_eq_tmk h (𝓑 := formCdga k 1) y.2 (coordForm k 1 i)
  refine ⟨
    { toFun := g
      map_add' := fun y y' ↦ Y.cotensorIncl_injective h _ (by
        rw [map_add, hg, hg, hg]
        exact map_add _ _ _)
      map_smul' := fun a y ↦ Y.cotensorIncl_injective h _ (by
        rw [RingHom.id_apply, cotensorIncl_smul, hg, hg, ParamExt.one_tm_smul_tmk
          (Cdga.mem_ofComm_gr.2 (.inl rfl)) (coordForm_mem k 1 i), mul_zero, Int.negOnePow_zero,
          one_smul]
        rfl) },
    fun m y hy ↦ ?_, hg, fun j y ↦ ?_⟩
  · change Y.cotensorIncl h _ (g y) ∈ (Y.dg.tensor (formCdga k 1)).gr m
    rw [hg]
    exact tmk_mem_tmodGr (zero_add m) (coordForm_mem k 1 i) hy
  · refine (congrArg (evalAt (formVertex k 1 j) Y.dg.toGrModule) (hg y)).trans ?_
    rw [evalAt_tmk, formVertex_coordForm, ite_smul, one_smul, zero_smul]

end Paths

/-! ### The lift of the higher Taylor coefficients to paths -/

section Lift

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

omit [CharZero k] in
/-- An `L∞`-algebroid over `A` in negative degrees has no higher anchors. -/
theorem IsConnective.strictAnchor (hX : X.IsConnective) : X.str.StrictAnchor :=
  X.str.strictAnchor_of_neg hX

omit [CharZero k] in
/-- A connective `L∞`-algebroid is zero in all degrees `i > -1`. -/
theorem IsConnective.gr_eq_bot (hX : X.IsConnective) (i : ℤ) (hi : -1 < i) : X.dg.gr i = ⊥ :=
  hX i (by lia)

/-- Let `F` be an `L∞`-morphism between `L∞`-algebroids without higher anchors, with the first
Taylor coefficient `F₁`. Then the anchor of `F c - F₁ (letter c)` is zero for every word `c`. -/
theorem anchor_F_sub (hX : X.str.StrictAnchor) (hY : Y.str.StrictAnchor) (F : X ⟶ Y)
    (c : GSym X.dg.gr) :
    Y.str.anchor (F.F c - F.linearPart (letter X.dg.gr c)) = 0 := by
  have h {Z : LInfAlgebroidCat (Cdga.ofComm k A)} (hZ : Z.str.StrictAnchor) (a c) :
      Z.str.Q a c = Z.str.Q a (ι Z.dg.gr (letter Z.dg.gr c)) := by
    refine (hZ.Q_apply a c).trans ((congrArg (· + _) ?_).trans (zero_add _))
    exact smul_zero (A := A) (counit Z.dg.gr c)
  have key (a : A) (c : GSym X.dg.gr) : Y.str.Q a (ι Y.dg.gr (F.F c)) = X.str.Q a c := by
    rw [F.map_Q, h hY a (expo F.F c), letter_expo F.isHomog_F F.F_one]
  refine Derivation.ext fun a ↦ ?_
  rw [map_sub]
  change Y.str.Q a (ι Y.dg.gr _) - Y.str.Q a (ι Y.dg.gr (F.F (ι X.dg.gr _))) = 0
  rw [key, key, ← h hX, sub_self]

/-- **The lift of the higher Taylor coefficients to paths.** Let `F` be an `L∞`-morphism between
`L∞`-algebroids without higher anchors, with the first Taylor coefficient `F₁`. There is a map `Ψ`
from the words of `X` to the paths in `Y` which sends a word `c` to the path
`t₀ (F c - F₁ (letter c))` from `F c - F₁ (letter c)` to zero. It is multilinear and has degree
zero, and it is zero on the words of length at most one. -/
theorem exists_lift_higher (hX : X.str.StrictAnchor) (hY : Y.str.StrictAnchor) (F : X ⟶ Y) :
    ∃ Ψ : GSym X.dg.gr →ₗ[k] (Y.paths hY).carrier, Ψ 1 = 0 ∧
      IsHomog (GSym.gr X.dg.gr) (Y.paths hY).dg.gr 0 Ψ ∧ IsLin X.dg.toGrModule 0 Ψ ∧
      (∀ x, Ψ (ι X.dg.gr x) = 0) ∧
      (∀ c, Y.cotensorIncl hY (formCdga k 1) (Ψ c) = tmk (formCdga k 1) Y.dg.toGrModule
        (coordForm k 1 0) (F.F c - F.linearPart (letter X.dg.gr c))) ∧
      (∀ c, Y.pathEval hY 0 (Ψ c) = F.F c - F.linearPart (letter X.dg.gr c)) ∧
      ∀ c, Y.pathEval hY 1 (Ψ c) = 0 := by
  obtain ⟨g, hg, hgt, hge⟩ := exists_coordPath hY 0
  let f : GSym X.dg.gr →ₗ[k] LinearMap.ker Y.str.anchor :=
    (F.F - F.linearPart.restrictScalars k ∘ₗ letter X.dg.gr).codRestrict
      ((LinearMap.ker Y.str.anchor).restrictScalars k) (anchor_F_sub hX hY F)
  have hf (c) : (f c : Y.carrier) = F.F c - F.linearPart (letter X.dg.gr c) := rfl
  refine ⟨g.restrictScalars k ∘ₗ f, ?_, fun i c hc ↦ ?_, fun i a ha x c ↦ ?_, fun x ↦ ?_,
    fun c ↦ hgt (f c), fun c ↦ ?_, fun c ↦ ?_⟩
  · refine (congrArg g (Subtype.ext ?_)).trans (map_zero g)
    rw [hf, letter_one, map_zero, F.F_one, sub_zero, ZeroMemClass.coe_zero]
  · rw [add_zero]
    refine hg i (f c) (sub_mem ?_ ?_)
    · simpa using F.isHomog_F i c hc
    · simpa using F.linearPart_mem _ _ (isHomog_letter i c hc)
  · rw [zero_mul, Int.negOnePow_zero, one_smul]
    refine (congrArg g (Subtype.ext ?_)).trans (map_smul g a _)
    rw [hf, SetLike.val_smul, hf, F.isLin_F.map_smul_mul, letter_ι_mul, letter_ι_mul, smul_sub,
      ← map_smul F.linearPart, smul_comm]
  · refine (congrArg g (Subtype.ext ?_)).trans (map_zero g)
    rw [hf, letter_ι, F.linearPart_apply, sub_self, ZeroMemClass.coe_zero]
  · exact (hge 0 (f c)).trans (ite_eq_left rfl)
  · exact (hge 1 (f c)).trans (ite_eq_right (by decide))

end Lift

/-! ### The mapping path object -/

section MappingPath

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- **The end points of the paths which start in the image of a quasi-isomorphism.** Let the first
Taylor coefficient `F₁` of `F` be a quasi-isomorphism, and let `Y` be connective. Then every element
`y` of `Y` is the end point of a path which starts at `F₁ x` for an element `x` of `X`. For `y` of
degree at most `-2` this is the path `t₁ y` from zero to `y`. An element of degree `-1` has the form
`y = F₁ x + d f`, and it is the end point of the path `F₁ x + t₁ d f`. -/
theorem exists_path_of_isQuasiIso (hY : Y.IsConnective) {F : X ⟶ Y}
    (hF : IsQuasiIso X.dg Y.dg (F.linearPart.restrictScalars k)) (y : Y.carrier) :
    ∃ x, ∃ v : (Y.paths hY.strictAnchor).carrier,
      Y.pathEval hY.strictAnchor 0 v = F.linearPart x ∧ Y.pathEval hY.strictAnchor 1 v = y := by
  obtain ⟨g, -, -, hg⟩ := exists_coordPath hY.strictAnchor 1
  -- the path `F₁ x + t₁ y` for an element `y` with zero anchor
  have key (x : X.carrier) {y : Y.carrier} (hy : Y.str.anchor y = 0) :
      ∃ v : (Y.paths hY.strictAnchor).carrier, Y.pathEval hY.strictAnchor 0 v = F.linearPart x ∧
        Y.pathEval hY.strictAnchor 1 v = F.linearPart x + y := by
    obtain ⟨w, hw⟩ := exists_cotensorIncl_eq_one_tmk hY.strictAnchor (𝓑 := formCdga k 1)
      (F.linearPart x)
    have e (i) : Y.pathEval hY.strictAnchor i w = F.linearPart x := by
      rw [cotensorEval_apply, hw, evalAt_tmk_one]
    exact ⟨w + g ⟨y, hy⟩, by rw [map_add, e, hg, ite_eq_right (by decide), add_zero],
      by rw [map_add, e, hg, ite_eq_left rfl]⟩
  induction y using Decomposition.inductionOn Y.dg.gr with
  | zero => exact ⟨0, 0, by rw [map_zero, map_zero], map_zero _⟩
  | add y y' h h' =>
    obtain ⟨x, v, h₀, h₁⟩ := h
    obtain ⟨x', v', h₀', h₁'⟩ := h'
    exact ⟨x + x', v + v', by rw [map_add, map_add, h₀, h₀'], by rw [map_add, h₁, h₁']⟩
  | @homogeneous n y =>
    obtain ⟨y, hy⟩ := y
    rcases eq_or_ne n (-1) with rfl | hn
    · have hdy : Y.dg.d y = 0 := by
        have h := Y.dg.d_mem hy
        rwa [hY _ (by lia), Submodule.mem_bot] at h
      obtain ⟨x, -, -, f, -, rfl⟩ := hF.surjective (-1) y hy hdy
      exact ⟨x, key x (by rw [← Y.str_ι]; exact hY.strictAnchor.anchor_q_ι f)⟩
    · obtain ⟨v, h₀, h₁⟩ := key 0 (Y.str.anchor_eq_zero_of_ne hn hy)
      exact ⟨0, v, h₀, by rw [h₁, map_zero, zero_add]⟩

/-- **The paths to zero which start in the image of a quasi-isomorphism.** Let the first Taylor
coefficient `F₁` of `F` be a quasi-isomorphism, and let `Y` be connective. Then the complex of the
pairs `(x, v)` of an element `x` of `X` and a path `v` from `F₁ x` to zero is acyclic. The
path `v` has the primitive `l` with the end point zero which is given by the integration of forms.
Its start is a primitive of `F₁ x`. So it has the form `F₁ b + d f` with `d b = x`, and
`(b, l - d (t₀ f))` is a primitive of `(x, v)`. -/
theorem exists_path_d_eq_of_isQuasiIso (hY : Y.IsConnective) {F : X ⟶ Y}
    (hF : IsQuasiIso X.dg Y.dg (F.linearPart.restrictScalars k)) {m : ℤ} {x : X.carrier}
    (hx : x ∈ X.dg.gr m) (hdx : X.dg.d x = 0) {v : (Y.paths hY.strictAnchor).carrier}
    (hv : v ∈ (Y.paths hY.strictAnchor).dg.gr m) (hdv : (Y.paths hY.strictAnchor).dg.d v = 0)
    (hv₀ : Y.pathEval hY.strictAnchor 0 v = F.linearPart x)
    (hv₁ : Y.pathEval hY.strictAnchor 1 v = 0) :
    ∃ b ∈ X.dg.gr (m - 1), X.dg.d b = x ∧ ∃ w ∈ (Y.paths hY.strictAnchor).dg.gr (m - 1),
      (Y.paths hY.strictAnchor).dg.d w = v ∧
      Y.pathEval hY.strictAnchor 0 w = F.linearPart b ∧ Y.pathEval hY.strictAnchor 1 w = 0 := by
  -- the primitive `l` of the path, contracted to the end point
  obtain ⟨l, hl, hdl, hl₁⟩ : ∃ l ∈ (Y.paths hY.strictAnchor).dg.gr (m - 1),
      (Y.paths hY.strictAnchor).dg.d l = v ∧ Y.pathEval hY.strictAnchor 1 l = 0 := by
    obtain ⟨η, hη, hη₁, hηd⟩ := Y.exists_cotensor_contraction hY.strictAnchor 1 1
    refine ⟨η v, sub_eq_add_neg m 1 ▸ hη m v hv, ?_, hη₁ v⟩
    have h := hηd v hv₁
    rwa [hdv, map_zero, add_zero] at h
  -- its start `J` is a primitive of `F₁ x`
  obtain ⟨J, hJ⟩ : ∃ J, Y.pathEval hY.strictAnchor 0 l = J := ⟨_, rfl⟩
  have hJm : J ∈ Y.dg.gr (m - 1) :=
    hJ ▸ (Y.isStrictHom_cotensorEval hY.strictAnchor (formVertex k 1 0)).map_mem _ l hl
  have hdJ : Y.dg.d J = F.linearPart x := by rw [← hJ, ← cotensorEval_d, hdl, hv₀]
  -- `J` is the sum of an element in the image of `F₁` and a boundary
  obtain ⟨b, hb, hdb, f, hf, hfa, hJb⟩ : ∃ b ∈ X.dg.gr (m - 1), X.dg.d b = x ∧
      ∃ f ∈ Y.dg.gr (m - 1 - 1), Y.str.anchor f = 0 ∧ J = F.linearPart b + Y.dg.d f := by
    obtain ⟨b, hb, hdb⟩ := hF.injective m x hx hdx J hJm hdJ.symm
    rcases le_or_gt 1 m with hm | hm
    · have hb₀ := F.linearPart_mem _ _ hb
      rw [hY _ (by lia), Submodule.mem_bot] at hJm hb₀
      exact ⟨b, hb, hdb, 0, zero_mem _, map_zero _, by rw [hJm, hb₀, map_zero, add_zero]⟩
    · obtain ⟨b', hb', hdb', f, hf, hJb⟩ := hF.surjective (m - 1) (J - F.linearPart b)
        (sub_mem hJm (F.linearPart_mem _ _ hb)) (by
          rw [map_sub, hdJ, ← F.linearPart_d X.str_ι Y.str_ι, hdb, sub_self])
      exact ⟨b + b', add_mem hb hb', by rw [map_add, hdb, hdb', add_zero], f, hf,
        Y.str.anchor_eq_zero_of_ne (by lia) hf, by
          rw [map_add, add_assoc]
          exact sub_eq_iff_eq_add'.1 hJb⟩
  -- the primitive is corrected by the boundary of `t₀ f`
  obtain ⟨g, hg, -, hge⟩ := exists_coordPath hY.strictAnchor 0
  have hw := (Y.paths hY.strictAnchor).dg.d_mem (hg _ ⟨f, hfa⟩ hf)
  rw [sub_add_cancel] at hw
  refine ⟨b, hb, hdb, l - (Y.paths hY.strictAnchor).dg.d (g ⟨f, hfa⟩), sub_mem hl hw, ?_, ?_, ?_⟩
  · rw [map_sub, hdl, (Y.paths hY.strictAnchor).dg.d_d, sub_zero]
  · rw [map_sub, cotensorEval_d, hge, ite_eq_left rfl, hJ, hJb, add_sub_cancel_right]
  · rw [map_sub, cotensorEval_d, hge, ite_eq_right (by decide), map_zero, hl₁, sub_zero]

/-- **The mapping path object.** Let `F : X → Y` be an `L∞`-morphism of `L∞`-algebroids over `A`,
where `Y` is connective and `X` has no higher anchors. There are an `L∞`-algebroid `P` over `A`,
strict morphisms `π : P → X` and `p : P → Y`, and an `L∞`-morphism `Φ` from `P` to the paths in `Y`
with the following properties. The start of `Φ` is `F ∘ π`, and the end of `Φ` is `p`. The map `π`
is surjective, and its kernel is acyclic. If the first Taylor coefficient `F₁` of `F` is a
quasi-isomorphism, then also `p` is surjective, and its kernel is acyclic.

In the proof the elements of `P` are the pairs `(x, v)` of an element `x` of `X` and a path `v` in
`Y` which starts at `F₁ x`, with `π (x, v) = x` and `p (x, v) = v 1`. -/
theorem exists_mappingPath (hX : X.str.StrictAnchor) (hY : Y.IsConnective) (F : X ⟶ Y) :
    ∃ (P : LInfAlgebroidCat (Cdga.ofComm k A)) (π : P.carrier →ₗ[A] X.carrier)
      (p : P.carrier →ₗ[A] Y.carrier)
      (hπ : IsStrictHom P.str.toPreLInfAlgebroid X.str.toPreLInfAlgebroid π)
      (hp : IsStrictHom P.str.toPreLInfAlgebroid Y.str.toPreLInfAlgebroid p)
      (Φ : P ⟶ Y.paths hY.strictAnchor),
      Φ ≫ Y.pathEvalHom hY.strictAnchor 0 = (hπ.toLInfHom : P ⟶ X) ≫ F ∧
      Φ ≫ Y.pathEvalHom hY.strictAnchor 1 = (hp.toLInfHom : P ⟶ Y) ∧
      (Function.Surjective π ∧ ∃ 𝓝, IsAcyclicKernel P.dg π 𝓝) ∧
      (IsQuasiIso X.dg Y.dg (F.linearPart.restrictScalars k) →
        Function.Surjective p ∧ ∃ 𝓝, IsAcyclicKernel P.dg p 𝓝) := by
  have h₀ := Y.isStrictHom_cotensorEval hY.strictAnchor (formVertex k 1 0)
  have h₁ := Y.isStrictHom_cotensorEval hY.strictAnchor (formVertex k 1 1)
  obtain ⟨Ψ, hΨ1, hΨ, hΨ', hΨι, -, heΨ₀, heΨ₁⟩ := exists_lift_higher hX hY.strictAnchor F
  obtain ⟨s, hs, hπ, Φ, hΦ, heΦ⟩ := LInfAlgebroid.exists_pullback X.str_ι
    (Y.paths hY.strictAnchor).str_ι Y.str_ι F h₀ hΨ1 hΨ hΨ' hΨι heΨ₀
  have e₁ (c) : (h₁.toLInfHom.comp Φ).F c = (Y.pathEval hY.strictAnchor 1 ∘ₗ
      pullbackSnd F.linearPart (Y.pathEval hY.strictAnchor 0)) (letter _ c) := by
    rw [LInfHom.toLInfHom_comp_F, hΦ, map_add]
    exact (congrArg (_ + ·) (heΨ₁ _)).trans (add_zero _)
  refine ⟨⟨_, _, s, hs⟩, _, _, hπ, IsStrictHom.of_letter (h₁.toLInfHom.comp Φ) e₁, Φ,
    LInfHom.ext (LinearMap.ext fun c ↦ ?_), LInfHom.ext (LinearMap.ext fun c ↦ e₁ c), ⟨?_, ?_⟩,
    fun hF ↦ ⟨fun y ↦ ?_, ?_⟩⟩
  · refine (LInfHom.toLInfHom_comp_F h₀ Φ c).trans ((heΦ c).trans ?_)
    change _ = F.F (expo (hπ.toLInfHom).F c)
    exact congrArg F.F (expo_comp_letter _ hπ.map_mem c).symm
  · exact pullbackFst_surjective (Y.cotensorEval_surjective hY.strictAnchor _)
  · obtain ⟨η, hη, hη₀, hηd⟩ := Y.exists_cotensor_contraction hY.strictAnchor 1 0
    refine exists_isAcyclicKernel_of_map_d _
      (fun z hz ↦ (congrArg X.dg.d hz).trans (map_zero _))
      fun m z hz hz₀ hdz ↦ exists_d_eq_of_pullbackFst_eq_zero (𝓨 := Y.dg) (hf := F.linearPart_mem)
        (hfd := F.linearPart_d X.str_ι Y.str_ι) (he := h₀.map_mem)
        (hed := Y.cotensorEval_d hY.strictAnchor _) (fun v hv hv₀ hdv ↦
          ⟨η v, sub_eq_add_neg m 1 ▸ hη m v hv, hη₀ v, ?_⟩) hz hz₀ hdz
    have h := hηd v hv₀
    rwa [hdv, map_zero, add_zero] at h
  · obtain ⟨x, v, hv₀, hv₁⟩ := exists_path_of_isQuasiIso hY hF y
    exact ⟨⟨(x, v), mem_pullbackSub.2 hv₀⟩, hv₁⟩
  · refine exists_isAcyclicKernel_of_map_d _ (fun z hz ↦ ?_) fun m z hz hz₁ hdz ↦ ?_
    · exact (Y.cotensorEval_d hY.strictAnchor _ _).trans
        ((congrArg Y.dg.d hz).trans (map_zero _))
    · obtain ⟨b, hb, hdb, w, hw, hdw, hw₀, hw₁⟩ := exists_path_d_eq_of_isQuasiIso hY hF hz.1
        (congrArg (pullbackFst _ _) hdz) hz.2 (congrArg (pullbackSnd _ _) hdz)
        (apply_pullbackSnd z) hz₁
      exact ⟨⟨(b, w), mem_pullbackSub.2 hw₀⟩, ⟨hb, hw⟩, hw₁, pullback_ext hdb hdw⟩

end MappingPath

end LInfAlgebroidCat

end HolFol
