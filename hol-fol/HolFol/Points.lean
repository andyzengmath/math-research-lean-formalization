module

public import HolFol.Filling
public import HolFol.PolynomialMappings

/-!
# Values at the points of the algebra of parameters

A point of the algebra `𝓑` of parameters is a homomorphism `ε : 𝓑 → k` of dg algebras to the ground
ring. For example, the vertices of a simplex are points of the algebra of polynomial forms on this
simplex. The value at `ε` sends `b ⊗ x` to `ε b • x`. It maps `𝓑 ⊗ 𝓐` and `𝓑 ⊗ 𝓦` to `𝓐` and `𝓦`,
and it is compatible with the differentials, the brackets and the anchors. So every `L∞`-morphism
between the scalar extensions to `𝓑` has a value at `ε`, which is an `L∞`-morphism over `𝓐`.

* `HolFol.evalAt`, `HolFol.evalHom`, `HolFol.evalS`: the value at a point, for elements of a module,
  for functions and for words;
* `HolFol.LInfAlgebroid.eval_q`, `HolFol.LInfAlgebroid.eval_Q`: the brackets and the anchors;
* `HolFol.LInfHom.eval`: the value of an `L∞`-morphism, which is compatible with compositions
  (`HolFol.LInfHom.eval_comp`) and with the change of parameters (`HolFol.LInfHom.eval_map`);
* `HolFol.formVertex`: the vertices of a simplex as points of the algebra of forms;
* `HolFol.LInfAlgebroidCat.nonempty_edge_iff`: the edges of a mapping space from `F` to `G` are the
  `L∞`-morphisms over the forms on the interval with the values `F` and `G` at the end points;
* `HolFol.LInfAlgebroidCat.nonempty_edge_of_cotensor`: a morphism to the extension with constant
  anchor gives an edge between its values at the end points. The converse is
  `HolFol.LInfAlgebroidCat.nonempty_edge_iff_paths`.
-/

@[expose] public section

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial Opposite SimplicialCategory

section Points

variable {k A B B' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring B'] [Algebra k B']
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- A point of the algebra `𝓑` of parameters: a homomorphism of dg algebras to the ground ring. -/
abbrev Cdga.Point (𝓑 : Cdga k B) : Type _ := CdgaHom 𝓑 (Cdga.ofComm k k)

/-- The elements of degree different from zero vanish at every point. -/
theorem Cdga.Point.eq_zero (ε : 𝓑.Point) {i : ℤ} (hi : i ≠ 0) {b : B} (hb : b ∈ 𝓑.gr i) :
    ε.toAlgHom b = 0 :=
  (Cdga.mem_ofComm_gr.1 (ε.map_mem hb)).resolve_left hi

/-- The differentials vanish at every point. -/
theorem Cdga.Point.apply_d (ε : 𝓑.Point) (b : B) : ε.toAlgHom (𝓑.d b) = 0 := ε.map_d b

/-- The value at the point `ε`: the linear map `b ⊗ x ↦ ε b • x`. -/
noncomputable def evalAt (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) : TMod 𝓑 𝓦 →ₗ[k] W :=
  evL ε.toAlgHom.toLinearMap

omit [IsScalarTower k A W] in
theorem evalAt_tmk (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (b : B) (x : W) :
    evalAt ε 𝓦 (tmk 𝓑 𝓦 b x) = ε.toAlgHom b • x := rfl

omit [IsScalarTower k A W] in
/-- The value of a constant element. -/
theorem evalAt_tmk_one (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (x : W) :
    evalAt ε 𝓦 (tmk 𝓑 𝓦 1 x) = x := by
  rw [evalAt_tmk, map_one ε.toAlgHom, one_smul]

omit [IsScalarTower k A W] in
/-- The value at a point is the change of parameters along this point. -/
theorem tmk_one_evalAt (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (y : TMod 𝓑 𝓦) :
    tmk (Cdga.ofComm k k) 𝓦 1 (evalAt ε 𝓦 y) = bmap 𝓦 ε y :=
  LinearMap.congr_fun (f := tmk (Cdga.ofComm k k) 𝓦 1 ∘ₗ evalAt ε 𝓦) (g := bmap 𝓦 ε)
    (tmk_ext_all fun b x ↦ by
      rw [LinearMap.comp_apply, evalAt_tmk, bmap_tmk, map_smul, ← LinearMap.smul_apply, ← map_smul,
        smul_eq_mul, mul_one]) y

theorem evalAt_mem (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (i : ℤ) (y : TMod 𝓑 𝓦)
    (hy : y ∈ (𝓦.tensor 𝓑).gr i) : evalAt ε 𝓦 y ∈ 𝓦.gr i :=
  map_mem_of_mem_tmodGr (evalAt ε 𝓦) (𝓦.gr i) (fun j l hjl b hb x hx ↦ by
    rw [evalAt_tmk]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [zero_add] at hjl
      exact Submodule.smul_mem _ _ (hjl ▸ hx)
    · rw [ε.eq_zero hj hb, zero_smul]
      exact zero_mem _) hy

omit [IsScalarTower k A W] in
/-- The value at a point commutes with the differentials. -/
theorem evalAt_d (ε : 𝓑.Point) (𝓦 : DGModule 𝓐 W) (y : TMod 𝓑 𝓦.toGrModule) :
    evalAt ε 𝓦.toGrModule (tmodD 𝓑 𝓦 y) = 𝓦.d (evalAt ε 𝓦.toGrModule y) :=
  LinearMap.congr_fun (f := evalAt ε 𝓦.toGrModule ∘ₗ tmodD 𝓑 𝓦)
    (g := 𝓦.d ∘ₗ evalAt ε 𝓦.toGrModule) (tmk_ext fun i j b hb x hx ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, tmodD_tmk 𝓦 hb, map_add, map_units_smul,
        evalAt_tmk, evalAt_tmk, evalAt_tmk, ε.apply_d, zero_smul, zero_add, map_smul]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [Int.negOnePow_zero, one_smul]
      · rw [ε.eq_zero hi hb, zero_smul, smul_zero]) y

omit [IsScalarTower k A W] in
/-- The value at a point after a change of parameters. -/
theorem evalAt_bmap (ε : 𝓑'.Point) (φ : CdgaHom 𝓑 𝓑') (𝓦 : GrModule 𝓐 W) (y : TMod 𝓑 𝓦) :
    evalAt ε 𝓦 (bmap 𝓦 φ y) = evalAt (ε.comp φ) 𝓦 y :=
  LinearMap.congr_fun (f := evalAt ε 𝓦 ∘ₗ bmap 𝓦 φ) (g := evalAt (ε.comp φ) 𝓦)
    (tmk_ext_all fun _ _ ↦ rfl) y

theorem evalAt_lmap (ε : 𝓑.Point) {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} (p : W →ₗ[A] M)
    (y : TMod 𝓑 𝓦) : evalAt ε 𝓜 (lmap 𝓑 (𝓜 := 𝓜) p y) = p (evalAt ε 𝓦 y) :=
  evL_lmap _ p y

/-- The value of functions at the point `ε`: the homomorphism `b ⊗ a ↦ ε b • a`. -/
noncomputable def evalHom (ε : 𝓑.Point) (𝓐 : Cdga k A) : CdgaHom (𝓑.tensor 𝓐) 𝓐 :=
  let φ : TAlg 𝓑 𝓐 →ₐ[k] A := GradedTensorProduct.lift 𝓑.gr 𝓐.gr
    ((Algebra.ofId k A).comp ε.toAlgHom) (.id k A) fun i j b a ↦ by
      change algebraMap k A (ε.toAlgHom b) * a =
        (j * i).negOnePow • ((a : A) * algebraMap k A (ε.toAlgHom b))
      rw [Algebra.commutes]
      rcases eq_or_ne i 0 with rfl | hi
      · rw [mul_zero, Int.negOnePow_zero, one_smul]
      · rw [ε.eq_zero hi b.2, map_zero, mul_zero, smul_zero]
  have hφ (b : B) (a : A) : algHomLin φ (tm 𝓑 𝓐 b a) = ε.toAlgHom b • a :=
    (Algebra.smul_def (ε.toAlgHom b) a).symm
  { toAlgHom := φ
    map_mem := fun {m _} hx ↦ map_mem_of_mem_tensorGr (algHomLin φ) (𝓐.gr m)
      (fun i j hij b hb a ha ↦ by
        rw [hφ]
        rcases eq_or_ne i 0 with rfl | hi
        · rw [zero_add] at hij
          exact Submodule.smul_mem _ _ (hij ▸ ha)
        · rw [ε.eq_zero hi hb, zero_smul]
          exact zero_mem _) hx
    map_d := fun x ↦ LinearMap.congr_fun (f := algHomLin φ ∘ₗ tensorD 𝓑 𝓐)
      (g := 𝓐.d ∘ₗ algHomLin φ) (tm_ext fun i j b hb a ha ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorD_tm hb, map_add, map_units_smul,
          hφ, hφ, hφ, ε.apply_d, zero_smul, zero_add, map_smul]
        rcases eq_or_ne i 0 with rfl | hi
        · rw [Int.negOnePow_zero, one_smul]
        · rw [ε.eq_zero hi hb, zero_smul, smul_zero]) x }

theorem evalHom_tm (ε : 𝓑.Point) (b : B) (a : A) :
    (evalHom ε 𝓐).toAlgHom (tm 𝓑 𝓐 b a) = ε.toAlgHom b • a :=
  (Algebra.smul_def (ε.toAlgHom b) a).symm

/-- The value of a constant function. -/
theorem evalHom_tm_one (ε : 𝓑.Point) (a : A) : (evalHom ε 𝓐).toAlgHom (tm 𝓑 𝓐 1 a) = a := by
  rw [evalHom_tm, map_one ε.toAlgHom, one_smul]

/-- The value of the product of a function and an element. -/
theorem evalAt_smul (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (a : TAlg 𝓑 𝓐) (y : TMod 𝓑 𝓦) :
    evalAt ε 𝓦 (a • y) = (evalHom ε 𝓐).toAlgHom a • evalAt ε 𝓦 y := by
  have h : (tensorSmulL 𝓑 𝓦).compr₂ (evalAt ε 𝓦) =
      ((Algebra.lsmul k k W).toLinearMap ∘ₗ algHomLin (evalHom ε 𝓐).toAlgHom).compl₂
        (evalAt ε 𝓦) := tm_tmk_ext fun i j i' j' b hb a ha b' hb' x hx ↦ by
    change evalAt ε 𝓦 (tm 𝓑 𝓐 b a • tmk 𝓑 𝓦 b' x) =
      (evalHom ε 𝓐).toAlgHom (tm 𝓑 𝓐 b a) • evalAt ε 𝓦 (tmk 𝓑 𝓦 b' x)
    rw [tm_smul_tmk ha hb', map_units_smul, evalAt_tmk, evalAt_tmk, evalHom_tm, map_mul]
    rcases eq_or_ne i' 0 with rfl | hi
    · rw [mul_zero, Int.negOnePow_zero, one_smul, smul_assoc, mul_smul, smul_comm a]
    · rw [ε.eq_zero hi hb', mul_zero, zero_smul, zero_smul, smul_zero, smul_zero]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) y

/-- The value of the words of `𝓑 ⊗ 𝓦` at the point `ε`. -/
noncomputable def evalS (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) :
    GSym (𝓦.tensor 𝓑).gr →ₐ[k] GSym 𝓦.gr :=
  GSym.map (evalAt ε 𝓦) (evalAt_mem ε 𝓦)

theorem evalS_ι_mul (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (y : TMod 𝓑 𝓦)
    (z : GSym (𝓦.tensor 𝓑).gr) :
    evalS ε 𝓦 (ι (𝓦.tensor 𝓑).gr y * z) = ι 𝓦.gr (evalAt ε 𝓦 y) * evalS ε 𝓦 z := by
  rw [map_mul, evalS, map_ι]

/-- The value of a constant word. -/
theorem evalS_incS (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (c : GSym 𝓦.gr) :
    evalS ε 𝓦 (incS 𝓑 𝓦 c) = c := by
  refine LinearMap.congr_fun (f := (evalS ε 𝓦).toLinearMap ∘ₗ (incS 𝓑 𝓦).toLinearMap) (g := .id)
    (GSym.hom_ext (by simp) fun i x hx c hc ↦ ?_) c
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply] at hc ⊢
  rw [ParamExt.incS_ι_mul, evalS_ι_mul, hc, evalAt_tmk_one]

/-- The value of a word is the change of parameters along the point. -/
theorem incS_evalS (ε : 𝓑.Point) (𝓦 : GrModule 𝓐 W) (z : GSym (𝓦.tensor 𝓑).gr) :
    incS (Cdga.ofComm k k) 𝓦 (evalS ε 𝓦 z) = bmapS 𝓦 ε z := by
  refine LinearMap.congr_fun
    (f := (incS (Cdga.ofComm k k) 𝓦).toLinearMap ∘ₗ (evalS ε 𝓦).toLinearMap)
    (g := (bmapS 𝓦 ε).toLinearMap) (GSym.hom_ext (by simp) fun i y hy z hz ↦ ?_) z
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hz ⊢
  rw [evalS_ι_mul, ParamExt.incS_ι_mul, hz, tmk_one_evalAt, map_mul, bmapS, map_ι]

theorem bijective_algebraMap_self (k : Type*) [CommRing k] :
    Function.Bijective (algebraMap k k) := Function.bijective_id

variable {𝓦 : DGModule 𝓐 W}

/-- **The brackets at a point.** The value of a bracket of elements of `𝓑 ⊗ 𝓦` is the bracket of
their values. -/
theorem LInfAlgebroid.eval_q (ε : 𝓑.Point) (s : LInfAlgebroid 𝓦.toGrModule)
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) :
    s.q (evalS ε 𝓦.toGrModule z) = evalAt ε 𝓦.toGrModule ((s.tensor 𝓑 hs).q z) :=
  (bijective_tmk_one (𝓑 := Cdga.ofComm k k) (bijective_algebraMap_self k) 𝓦.toGrModule).1 <| by
    rw [← (s.tensor_spec _ hs).2.1, incS_evalS, tmk_one_evalAt]
    exact (s.tensor_bmap ε hs).1 z

/-- **The anchors at a point.** The value of the anchor of elements of `𝓑 ⊗ 𝓦` on a function is the
anchor of their values. -/
theorem LInfAlgebroid.eval_Q (ε : 𝓑.Point) (s : LInfAlgebroid 𝓦.toGrModule)
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) (a : TAlg 𝓑 𝓐) (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) :
    s.Q ((evalHom ε 𝓐).toAlgHom a) (evalS ε 𝓦.toGrModule z) =
      (evalHom ε 𝓐).toAlgHom ((s.tensor 𝓑 hs).Q a z) := by
  have h (a : TAlg 𝓑 𝓐) : tm (Cdga.ofComm k k) 𝓐 1 ((evalHom ε 𝓐).toAlgHom a) =
      (ε.tensor 𝓐).toAlgHom a :=
    LinearMap.congr_fun (f := tm (Cdga.ofComm k k) 𝓐 1 ∘ₗ algHomLin (evalHom ε 𝓐).toAlgHom)
      (g := algHomLin (ε.tensor 𝓐).toAlgHom) (tm_ext fun i j b _ a _ ↦ by
        change tm (Cdga.ofComm k k) 𝓐 1 ((evalHom ε 𝓐).toAlgHom (tm 𝓑 𝓐 b a)) =
          (ε.tensor 𝓐).toAlgHom (tm 𝓑 𝓐 b a)
        rw [evalHom_tm, CdgaHom.tensor_tm, map_smul, ← LinearMap.smul_apply, ← map_smul,
          smul_eq_mul, mul_one]) a
  refine (bijective_tm_one (𝓑 := Cdga.ofComm k k) 𝓐 (bijective_algebraMap_self k)).1 ?_
  rw [h, ← (s.tensor_spec _ hs).2.2.1, h, incS_evalS]
  exact (s.tensor_bmap ε hs).2 a z

end Points

section Morphisms

variable {k A B B' : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] [Ring B]
  [Algebra k B] [Ring B'] [Algebra k B']
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B} {𝓑' : Cdga k B'}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {W'' : Type*} [AddCommGroup W''] [Module k W''] [Module A W''] [IsScalarTower k A W'']
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓦'' : DGModule 𝓐 W''}
  {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}
  {s'' : LInfAlgebroid 𝓦''.toGrModule} {hs'' : ∀ x, s''.q (ι 𝓦''.gr x) = 𝓦''.d x}

namespace LInfHom

/-- The value of an `L∞`-morphism between scalar extensions at a point of the algebra of
parameters. -/
noncomputable def eval (ε : 𝓑.Point)
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid :=
  (baseEquiv (𝓑 := Cdga.ofComm k k) hs hs' (bijective_algebraMap_self k)).symm (F.map ε)

/-- The Taylor coefficients of the value are the values of the Taylor coefficients. -/
theorem eval_spec (ε : 𝓑.Point)
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid)
    (z : GSym (𝓦.toGrModule.tensor 𝓑).gr) :
    (F.eval ε).F (evalS ε 𝓦.toGrModule z) = evalAt ε 𝓦'.toGrModule (F.F z) :=
  (bijective_tmk_one (𝓑 := Cdga.ofComm k k) (bijective_algebraMap_self k) 𝓦'.toGrModule).1 <| by
    rw [← baseEquiv_incS (hs := hs) (hs' := hs') (bijective_algebraMap_self k), eval,
      Equiv.apply_symm_apply, incS_evalS, map_spec, tmk_one_evalAt]

/-- The value at a point on the words of `𝓦`. -/
theorem eval_F (ε : 𝓑.Point)
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid)
    (c : GSym 𝓦.gr) :
    (F.eval ε).F c = evalAt ε 𝓦'.toGrModule (F.F (incS 𝓑 𝓦.toGrModule c)) := by
  rw [← eval_spec, evalS_incS]

/-- The value of a composition is the composition of the values. -/
theorem eval_comp (ε : 𝓑.Point)
    (G : LInfHom (s'.tensor 𝓑 hs').toPreLInfAlgebroid (s''.tensor 𝓑 hs'').toPreLInfAlgebroid)
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    (G.comp F).eval ε = (G.eval ε).comp (F.eval ε) := by
  refine (baseEquiv (𝓑 := Cdga.ofComm k k) hs hs'' (bijective_algebraMap_self k)).injective ?_
  rw [baseEquiv_comp hs hs' hs'', eval, eval, eval, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, comp_map]

/-- The value at a point after a change of parameters. -/
theorem eval_map (ε : 𝓑'.Point) (φ : CdgaHom 𝓑 𝓑')
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid) :
    (F.map φ).eval ε = F.eval (ε.comp φ) :=
  congrArg _ (F.map_comp ε φ).symm

/-- The value of the extension of `F` to constant parameters is `F`. -/
theorem eval_baseEquiv (hB : Function.Bijective (algebraMap k B)) (ε : 𝓑.Point)
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    (baseEquiv (𝓑 := 𝓑) hs hs' hB F).eval ε = F :=
  LInfHom.ext (LinearMap.ext fun c ↦ by rw [eval_F, baseEquiv_incS, evalAt_tmk_one])

/-- If `k → 𝓑` is bijective, then the value at a point determines an `L∞`-morphism. -/
theorem eq_baseEquiv_iff (hB : Function.Bijective (algebraMap k B)) (ε : 𝓑.Point)
    {G : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid}
    {F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid} :
    G = baseEquiv hs hs' hB F ↔ G.eval ε = F := by
  refine ⟨fun h ↦ h ▸ eval_baseEquiv hB ε F, fun h ↦ ?_⟩
  obtain ⟨F', rfl⟩ := (baseEquiv (𝓑 := 𝓑) hs hs' hB).surjective G
  rw [eval_baseEquiv] at h
  rw [h]

end LInfHom

end Morphisms

section Vertices

variable (k : Type*) [CommRing k]

/-- The only point of the algebra of forms on the simplex `Δ ^ 0`. -/
noncomputable def formPoint : (formCdga k 0).Point where
  toAlgHom := (AlgEquiv.ofBijective (Algebra.ofId k (Form k 0))
    (bijective_algebraMap_form_zero k)).symm.toAlgHom
  map_mem {i b} hb := by
    refine Cdga.mem_ofComm_gr.2 (or_iff_not_imp_left.2 fun hi ↦ ?_)
    obtain ⟨r, rfl⟩ := (bijective_algebraMap_form_zero k).2 b
    have h : algebraMap k (Form k 0) r = 0 := by
      have h₀ : algebraMap k (Form k 0) r ∈ (formCdga k 0).gr 0 := by
        rw [Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ _ (ParamExt.one_mem_gr _)
      by_contra hne
      exact hi (DirectSum.degree_eq_of_mem_mem (formCdga k 0).gr hb h₀ hne)
    rw [h, map_zero]
  map_d b := by
    obtain ⟨r, rfl⟩ := (bijective_algebraMap_form_zero k).2 b
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Cdga.d_one, smul_zero, map_zero]
    rfl

/-- The vertex `i` of the simplex `Δ ^ n` as a point of the algebra of forms. -/
noncomputable def formVertex (n : ℕ) (i : Fin (n + 1)) : (formCdga k n).Point :=
  (formPoint k).comp (formMap k fun _ ↦ i)

/-- The constant form with the value of `c` at a vertex is the restriction of `c` to this vertex. -/
theorem algebraMap_formVertex (n : ℕ) (i : Fin (n + 1)) (c : Form k n) :
    algebraMap k (Form k 0) ((formVertex k n i).toAlgHom c) =
      (formMap k fun _ : Fin 1 ↦ i).toAlgHom c :=
  (AlgEquiv.ofBijective (Algebra.ofId k (Form k 0))
    (bijective_algebraMap_form_zero k)).apply_symm_apply _

/-- The coordinate `tⱼ` is one at the vertex `j` and zero at the other vertices. -/
theorem formVertex_coordForm (n : ℕ) (i j : Fin (n + 1)) :
    (formVertex k n i).toAlgHom (coordForm k n j) = if i = j then 1 else 0 := by
  refine (bijective_algebraMap_form_zero k).1 ?_
  rw [algebraMap_formVertex, formMap_coordForm]
  split_ifs with h
  · rw [Finset.filter_true_of_mem fun _ _ ↦ h, sum_coordForm, map_one]
  · rw [Finset.filter_false_of_mem fun _ _ ↦ h, Finset.sum_empty, map_zero]

/-- The restriction to a vertex, for the forms on a simplex of any dimension. -/
theorem formMap_const (m n : ℕ) (i : Fin (n + 1)) (c : Form k n) :
    (formMap k fun _ : Fin (m + 1) ↦ i).toAlgHom c =
      algebraMap k (Form k m) ((formVertex k n i).toAlgHom c) := by
  have h : (fun _ : Fin (m + 1) ↦ i) = (fun _ : Fin 1 ↦ i) ∘ fun _ ↦ 0 := rfl
  rw [h, formMap_comp]
  refine (congrArg (formMap k fun _ ↦ 0).toAlgHom (algebraMap_formVertex k n i c)).symm.trans ?_
  exact AlgHom.commutes _ _

/-- The vertices of a face. -/
theorem formVertex_comp_formMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    (formVertex k m i).comp (formMap k f) = formVertex k n (f i) := by
  refine formHom_ext k fun j ↦ ?_
  change (formVertex k m i).toAlgHom ((formMap k f).toAlgHom _) = _
  rw [formMap_coordForm, map_sum, formVertex_coordForm]
  simp only [formVertex_coordForm, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]

end Vertices

universe u

namespace LInfAlgebroidCat

section Edges

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {X Y Z : LInfAlgebroidCat 𝓐}

/-- The vertex of the mapping space which belongs to a morphism. -/
theorem homEquiv'_eq (F : X ⟶ Y) :
    homEquiv' X Y F = LInfHom.baseEquiv X.str_ι Y.str_ι (bijective_algebraMap_form_zero k) F :=
  (SSet.unitHomEquiv (mapSSet X.str_ι Y.str_ι)).apply_symm_apply _

/-- **The edges of a mapping space.** There is an edge from `F` to `G` in the mapping space from `X`
to `Y` if and only if there is an `L∞`-morphism `Ω (Δ ^ 1) ⊗ X → Ω (Δ ^ 1) ⊗ Y` with the value `F`
at the vertex `0` and the value `G` at the vertex `1`. -/
theorem nonempty_edge_iff {F G : X ⟶ Y} :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) ↔
      ∃ K : LInfHom (X.str.tensor (formCdga k 1) X.str_ι).toPreLInfAlgebroid
        (Y.str.tensor (formCdga k 1) Y.str_ι).toPreLInfAlgebroid,
        K.eval (formVertex k 1 0) = F ∧ K.eval (formVertex k 1 1) = G := by
  have h (K : LInfHom (X.str.tensor (formCdga k 1) X.str_ι).toPreLInfAlgebroid
      (Y.str.tensor (formCdga k 1) Y.str_ι).toPreLInfAlgebroid) (i j : Fin 2)
      (hij : i.succAbove 0 = j) (F : X ⟶ Y) :
      (sHom X Y).δ i (show (sHom X Y) _⦋1⦌ from K) = homEquiv' X Y F ↔
        K.eval (formVertex k 1 j) = F := by
    rw [homEquiv'_eq]
    refine (LInfHom.eq_baseEquiv_iff (bijective_algebraMap_form_zero k) (formPoint k)).trans ?_
    have e : ⇑(SimplexCategory.δ i).toOrderHom = fun _ : Fin 1 ↦ j := funext fun l : Fin 1 ↦
      (congrArg i.succAbove (Subsingleton.elim l 0)).trans hij
    have e' : formPullback k (SimplexCategory.δ i) = formMap k fun _ : Fin 1 ↦ j :=
      congrArg (formMap k) e
    change LInfHom.eval (formPoint k) (K.map (formPullback k (SimplexCategory.δ i))) = F ↔ _
    rw [LInfHom.eval_map, e']
    exact Iff.rfl
  constructor
  · rintro ⟨e⟩
    exact ⟨e.edge, (h _ 1 0 rfl F).1 e.src_eq, (h _ 0 1 rfl G).1 e.tgt_eq⟩
  · rintro ⟨K, hF, hG⟩
    exact ⟨.mk K ((h K 1 0 rfl F).2 hF) ((h K 0 1 rfl G).2 hG)⟩

/-- The composition with a morphism preserves edges. -/
theorem nonempty_edge_comp_right {F G : X ⟶ Y}
    (h : Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G))) (H : Y ⟶ Z) :
    Nonempty (SSet.Edge (homEquiv' X Z (F ≫ H)) (homEquiv' X Z (G ≫ H))) := by
  rw [nonempty_edge_iff] at h ⊢
  obtain ⟨K, rfl, rfl⟩ := h
  obtain ⟨H', hH'⟩ := LInfHom.exists_of_base (𝓑 := formCdga k 1) (hs := Y.str_ι) (hs' := Z.str_ι) H
  have e (ε : (formCdga k 1).Point) : H'.eval ε = H :=
    LInfHom.ext (LinearMap.ext fun c ↦ by rw [LInfHom.eval_F, hH', evalAt_tmk_one])
  exact ⟨H'.comp K, by rw [LInfHom.eval_comp, e]; rfl, by rw [LInfHom.eval_comp, e]; rfl⟩

/-- The composition with a morphism preserves edges. -/
theorem nonempty_edge_comp_left (H : X ⟶ Y) {F G : Y ⟶ Z}
    (h : Nonempty (SSet.Edge (homEquiv' Y Z F) (homEquiv' Y Z G))) :
    Nonempty (SSet.Edge (homEquiv' X Z (H ≫ F)) (homEquiv' X Z (H ≫ G))) := by
  rw [nonempty_edge_iff] at h ⊢
  obtain ⟨K, rfl, rfl⟩ := h
  obtain ⟨H', hH'⟩ := LInfHom.exists_of_base (𝓑 := formCdga k 1) (hs := X.str_ι) (hs' := Y.str_ι) H
  have e (ε : (formCdga k 1).Point) : H'.eval ε = H :=
    LInfHom.ext (LinearMap.ext fun c ↦ by rw [LInfHom.eval_F, hH', evalAt_tmk_one])
  exact ⟨K.comp H', by rw [LInfHom.eval_comp, e]; rfl, by rw [LInfHom.eval_comp, e]; rfl⟩

end Edges

section Cotensor

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  {X Y : LInfAlgebroidCat (Cdga.ofComm k A)}

/-- A morphism to the extension with constant anchor `Y ⊠ Ω (Δ ^ 1)` with the values `F` and `G` at
the end points gives an edge from `F` to `G` in the mapping space. -/
theorem nonempty_edge_of_cotensor (h : Y.str.StrictAnchor) (H : X ⟶ Y.cotensor h (formCdga k 1))
    {F G : X ⟶ Y}
    (h₀ : ∀ c, evalAt (formVertex k 1 0) _ (Y.cotensorIncl h _ (H.F c)) = F.F c)
    (h₁ : ∀ c, evalAt (formVertex k 1 1) _ (Y.cotensorIncl h _ (H.F c)) = G.F c) :
    Nonempty (SSet.Edge (homEquiv' X Y F) (homEquiv' X Y G)) := by
  obtain ⟨e, he⟩ := exists_cotensorEquiv (X := X) (Y := Y) (h := h) (formCdga k 1)
  have hK (c) : (e.symm H).F (incS _ _ c) = Y.cotensorIncl h _ (H.F c) := by
    rw [← he, Equiv.apply_symm_apply]
  exact nonempty_edge_iff.2 ⟨e.symm H,
    LInfHom.ext (LinearMap.ext fun c ↦ by rw [LInfHom.eval_F, hK, h₀]),
    LInfHom.ext (LinearMap.ext fun c ↦ by rw [LInfHom.eval_F, hK, h₁])⟩

end Cotensor

end LInfAlgebroidCat

end HolFol
