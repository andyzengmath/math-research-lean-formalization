module

public import HolFol.MappingSpace
public import HolFol.Derivations

/-!
# Morphisms to a target with injective anchor

Let `t` be an `L∞`-algebroid in which an element with zero anchor is zero, for example an algebroid
of derivations. An `L∞`-morphism is compatible with the anchors, and here this condition determines
it:

* There is at most one `L∞`-morphism from an `L∞`-algebroid `s` to `t`
  (`HolFol.LInfHom.eq_of_injective_anchor`). Multilinear maps of degree zero which are compatible
  with the anchors are the Taylor coefficients of an `L∞`-morphism
  (`HolFol.LInfHom.ofInjectiveAnchor`).
* The scalar extension of `t` to an algebra of parameters which is free over `k` has the same
  property (`HolFol.LInfAlgebroid.eq_zero_of_tensor_Q_eq_zero`). So the mapping space from `s` to
  `t` is a point if there is an `L∞`-morphism from `s` to `t` (`HolFol.nonempty_unique_mapSSet`).
* Let `p` and `p'` be strict morphisms from `s` and `s'` to `t`. Then every `L∞`-morphism `F` from
  `s` to `s'` satisfies `p' F₁ = p` and `p' F_n = 0` for `n ≥ 2`, also after an extension of scalars
  to an algebra which is free over `k` (`HolFol.LInfHom.lmap_eq_of_injective_anchor`). So the whole
  mapping space from `s` to `s'` is the space of comparisons over `t`
  (`HolFol.nonempty_homSSet_iso_mapSSet`). It is a contractible Kan complex if `p'` is surjective,
  the kernel of `p'` is acyclic for a finite filtration, `s` is graded projective with generators in
  degrees which are bounded above, and the dg algebra `𝓐` has no nonzero elements of negative degree
  (`HolFol.isContractibleKan_mapSSet`).

Every `L∞`-algebroid over a commutative algebra in degree zero has a unique `L∞`-morphism to the
algebroid of all derivations. Its Taylor coefficients are the anchor and the higher anchors
(`HolFol.PreLInfAlgebroid.anchorHom`).
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct Simplicial Opposite

/-- Let `B` be free over `k`. If zero is the only element of `M` on which all maps `φ i` vanish,
then zero is the only element of `B ⊗ M` on which all maps `B ⊗ φ i` vanish. -/
theorem eq_zero_of_lTensor_eq_zero {k B M N κ : Type*} [CommRing k] [AddCommGroup B] [Module k B]
    [Module.Free k B] [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (φ : κ → M →ₗ[k] N) (h : ∀ x, (∀ i, φ i x = 0) → x = 0) {y : B ⊗[k] M}
    (hy : ∀ i, (φ i).lTensor B y = 0) : y = 0 := by
  let b := Module.Free.chooseBasis k B
  have key : ∀ i j (z : B ⊗[k] M), equivFinsuppOfBasisLeft b ((φ i).lTensor B z) j =
      φ i (equivFinsuppOfBasisLeft b z j) := fun i j z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul x m => simp
    | add z z' hz hz' => simp only [map_add, _root_.add_apply, hz, hz']
  refine (equivFinsuppOfBasisLeft (N := M) b).injective (Finsupp.ext fun j ↦ ?_)
  rw [map_zero]
  exact h _ fun i ↦ by rw [← key, hy, map_zero]; rfl

section Unique

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜}

/-- **Uniqueness of morphisms to a target with injective anchor.** If zero is the only element of
`t` with zero anchor, then there is at most one `L∞`-morphism from `s` to `t`. -/
theorem LInfHom.eq_of_injective_anchor (hinj : ∀ x, (∀ a, t.Q a (ι 𝓜.gr x) = 0) → x = 0)
    (F G : LInfHom s t) : F = G := by
  -- the difference vanishes on the words with at most `n` letters
  have main (n : ℕ) : VanishLE n (G.F - F.F) := by
    induction n with
    | zero =>
      intro r hr c hc
      obtain rfl := Nat.le_zero.1 hr
      rw [eq_counit_smul_one hc, map_smul, LinearMap.sub_apply, F.F_one, G.F_one, sub_zero,
        smul_zero]
    | succ n ih =>
      refine fun r hr c hc ↦ hinj _ fun a ↦ ?_
      have h := expo_add_apply F.isHomog_F F.F_one (G.isHomog_F.sub F.isHomog_F) ih hr hc
      rw [add_sub_cancel] at h
      have h' := (F.map_Q a c).symm.trans (G.map_Q a c)
      rw [h, map_add] at h'
      exact left_eq_add.1 h'
  exact LInfHom.ext (hom_ext_ar fun n c hc ↦ (sub_eq_zero.1 (main n n le_rfl c hc)).symm)

/-- **Existence of morphisms to a target with injective anchor.** Suppose that zero is the only
element of `t` with zero anchor. Then multilinear maps `F` of degree zero which are compatible with
the anchors are the Taylor coefficients of an `L∞`-morphism: the compatibility with the brackets
follows. -/
def LInfHom.ofInjectiveAnchor (hinj : ∀ x, (∀ a, t.Q a (ι 𝓜.gr x) = 0) → x = 0)
    (F : GSym 𝓦.gr →ₗ[k] M) (F_one : F 1 = 0) (isHomog_F : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F)
    (isLin_F : IsLin 𝓦 0 F) (map_Q : ∀ a c, s.Q a c = t.Q a (expo F c)) : LInfHom s t where
  F := F
  F_one := F_one
  isHomog_F := isHomog_F
  isLin_F := isLin_F
  map_Q := map_Q
  map_q := by
    -- the anchors of the two sides of the equation agree
    have key (a : A) (c : GSym 𝓦.gr) :
        t.Q a (coder t.q (expo F c)) = t.Q a (expo F (coder s.q c)) := by
      induction a using Decomposition.inductionOn 𝓐.gr with
      | zero => simp
      | add a b ha hb => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb]
      | @homogeneous i a =>
        have e : TensorProduct.lift (t.Q ∘ₗ t.Q a) ∘ₗ TensorProduct.map (expo F) (expo F) =
            TensorProduct.lift (s.Q ∘ₗ s.Q a) := TensorProduct.ext' fun u v ↦ by simp [map_Q]
        have h : ins (t.Q a) t.Q (expo F c) = ins (s.Q a) s.Q c := by
          rw [ins, LinearMap.comp_apply, comul_expo isHomog_F F_one]
          exact LinearMap.congr_fun e (comul c)
        have h' := t.Q_Q a.2 (expo F c)
        rw [h, ← s.Q_Q a.2 c, add_right_inj, map_Q] at h'
        exact smul_left_cancel _ h'
    -- the defect vanishes on the words with at most `n` letters
    have main (n : ℕ) : VanishLE n (t.q ∘ₗ expo F - F ∘ₗ coder s.q) := by
      induction n with
      | zero =>
        intro r hr c hc
        obtain rfl := Nat.le_zero.1 hr
        rw [eq_counit_smul_one hc, map_smul, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.comp_apply, expo_one F_one, t.q_one, coder_one, s.q_one, map_zero, map_zero,
          sub_zero, smul_zero]
      | succ n ih =>
        intro r hr c hc
        rcases Nat.lt_or_eq_of_le hr with hr | rfl
        · exact ih r (Nat.lt_succ_iff.1 hr) c hc
        · refine hinj _ fun a ↦ ?_
          rw [← LInfHom.ins_apply_of_vanishLE F_one ih hc, LInfHom.ins_sub_left,
            ← GSym.coder_expo isHomog_F F_one,
            ← GSym.expo_coder isHomog_F F_one s.isHomog_q s.q_one, map_sub, key, sub_self]
    exact fun c ↦ sub_eq_zero.1 (LinearMap.congr_fun (hom_ext_ar
      (f := t.q ∘ₗ expo F - F ∘ₗ coder s.q) (g := 0) fun n c hc ↦ main n n le_rfl c hc) c)

end Unique

section Anchor

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {𝓐 : Cdga k A} {𝓑 : Cdga k B}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}

/-- The anchor of the scalar extension on one letter. -/
theorem LInfAlgebroid.tensor_Q_ι (ℓ : LInfAlgebroid 𝓜.toGrModule)
    (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x) {j : ℤ} {a : A} (ha : a ∈ 𝓐.gr j) (b : B) (x : M) :
    (ℓ.tensor 𝓑 hℓ).Q (tm 𝓑 𝓐 1 a) (ι _ (tmk 𝓑 𝓜.toGrModule b x)) =
      tm 𝓑 𝓐 (sg 𝓑.gr (j + 1) b) (ℓ.Q a (ι _ x)) := by
  induction b using Decomposition.inductionOn 𝓑.gr with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
  | @homogeneous i b =>
    have h := (ℓ.tensor 𝓑 hℓ).isLin_Q (ParamExt.one_tm_mem (𝓑 := 𝓑) ha) (ParamExt.tm_one_mem b.2)
      (tmk 𝓑 𝓜.toGrModule 1 x) 1
    rw [ParamExt.tm_one_smul_one_tmk, mul_one, mul_one] at h
    have e := (ℓ.tensor_spec 𝓑 hℓ).2.2.1 a (ι _ x)
    rw [ParamExt.incS_ι] at e
    rw [sg_apply b.2, tm_units_smul_left]
    exact h.trans (congrArg (((j + 1) * i).negOnePow • ·)
      ((congrArg (tm 𝓑 𝓐 (b : B) 1 • ·) e).trans (ParamExt.tm_one_mul_one_tm (b : B) _)))

/-- Let `𝓑` be free over `k`. An element of the scalar extension on which the functions of `𝓐` act
by zero is zero, if this holds for the elements of `ℓ`. -/
theorem LInfAlgebroid.eq_zero_of_tensor_Q_eq_zero [Module.Free k B]
    (ℓ : LInfAlgebroid 𝓜.toGrModule) (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x)
    (h : ∀ x, (∀ a, ℓ.Q a (ι 𝓜.gr x) = 0) → x = 0) {y : TMod 𝓑 𝓜.toGrModule}
    (hy : ∀ a, (ℓ.tensor 𝓑 hℓ).Q (tm 𝓑 𝓐 1 a) (ι _ y) = 0) : y = 0 := by
  refine eq_zero_of_lTensor_eq_zero (B := B) (fun a : Σ j, 𝓐.gr j ↦ ℓ.Q (a.2 : A) ∘ₗ ι 𝓜.gr)
    (fun x hx ↦ h x fun a ↦ ?_) fun ⟨j, a⟩ ↦ ?_
  · induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add a a' ha ha' => rw [map_add, LinearMap.add_apply, ha, ha', add_zero]
    | homogeneous a => exact hx ⟨_, a⟩
  -- the function `a` acts on the second factor, up to a sign which depends on the first factor
  have key : (ℓ.tensor 𝓑 hℓ).Q (tm 𝓑 𝓐 1 a) ∘ₗ ι (𝓜.tensor 𝓑).gr =
      (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).toLinearMap ∘ₗ (sg 𝓑.gr (j + 1)).rTensor A ∘ₗ
        (ℓ.Q (a : A) ∘ₗ ι 𝓜.gr).lTensor B :=
    TensorProduct.ext' fun b x ↦ ℓ.tensor_Q_ι hℓ a.2 b x
  have h0 : (sg 𝓑.gr (j + 1)).rTensor A ((ℓ.Q (a : A) ∘ₗ ι 𝓜.gr).lTensor B y) = 0 :=
    (GradedTensorProduct.of k 𝓑.gr 𝓐.gr).injective
      ((LinearMap.congr_fun key y).symm.trans ((hy a).trans (map_zero _).symm))
  have h1 := congrArg ((sg 𝓑.gr (-(j + 1))).rTensor A) h0
  rwa [← LinearMap.rTensor_comp_apply, sg_comp_sg, neg_add_cancel, sg_zero, LinearMap.rTensor_id,
    LinearMap.id_apply, map_zero] at h1

variable {s : LInfAlgebroid 𝓦.toGrModule} {hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x}
  {s' : LInfAlgebroid 𝓦'.toGrModule} {hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x}

/-- **The scalar extension of a morphism.** Every `L∞`-morphism `P` extends to the scalar
extensions. -/
theorem LInfHom.exists_tensor [Algebra ℚ k]
    (P : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) :
    ∃ F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid,
      ∀ c, F.F (incS 𝓑 𝓦.toGrModule c) = tmk 𝓑 𝓦'.toGrModule 1 (P.F c) := by
  obtain ⟨-, hq, hQ, -⟩ := s'.tensor_spec 𝓑 hs'
  have hE (c) : expo (ℳ := (𝓦'.tensor 𝓑).gr) (tmk 𝓑 𝓦'.toGrModule 1 ∘ₗ P.F) c =
      incS 𝓑 𝓦'.toGrModule (expo P.F c) :=
    (map_expo P.isHomog_F P.F_one _ (fun _ _ ↦ tmk_one_mem) c).symm
  refine LInfHom.exists_of_incS (f := tmk 𝓑 𝓦'.toGrModule 1 ∘ₗ P.F) ?_
    (fun i c hc ↦ tmk_one_mem (P.isHomog_F i c hc)) (fun i a ha x c ↦ ?_) (fun c ↦ ?_) fun a c ↦ ?_
  · rw [LinearMap.comp_apply, P.F_one, map_zero]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, P.isLin_F ha, zero_mul, Int.negOnePow_zero,
      one_smul, ParamExt.one_tm_smul_one_tmk]
  · rw [hE, hq, P.map_q]
    rfl
  · rw [hE, hQ, P.map_Q]

/-- **Every morphism is a morphism over a target with injective anchor.** Let `𝓑` be free over `k`,
and let `p : 𝓦 → 𝓜` and `p' : 𝓦' → 𝓜` be strict morphisms to an `L∞`-algebroid in which an element
with zero anchor is zero. Then every `L∞`-morphism `F` between the scalar extensions satisfies
`p' F₁ = p` and `p' F_n = 0` for `n ≥ 2`. -/
theorem LInfHom.lmap_eq_of_injective_anchor [Algebra ℚ k] [Module.Free k B]
    {ℓ : LInfAlgebroid 𝓜.toGrModule} (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x)
    (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓜.gr x) = 0) → x = 0) {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p')
    (F : LInfHom (s.tensor 𝓑 hs).toPreLInfAlgebroid (s'.tensor 𝓑 hs').toPreLInfAlgebroid)
    (z : GSym (𝓦.tensor 𝓑).gr) :
    lmap 𝓑 (𝓜 := 𝓜.toGrModule) p' (F.F z) = lmap 𝓑 (𝓜 := 𝓜.toGrModule) p (letter _ z) :=
  (LInfHom.toLInfHom_comp_F (hp'.tensor 𝓑 hs' hℓ) F z).symm.trans <|
    congrArg (fun G ↦ LInfHom.F G z) (LInfHom.eq_of_injective_anchor
      (fun _ hy ↦ ℓ.eq_zero_of_tensor_Q_eq_zero hℓ hinj fun a ↦ hy (tm 𝓑 𝓐 1 a))
      ((hp'.tensor 𝓑 hs' hℓ).toLInfHom.comp F) (hp.tensor 𝓑 hs hℓ).toLInfHom)

end Anchor

section Space

variable {k A W W' M : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The extension property is invariant under isomorphisms. -/
theorem IsContractibleKan.of_iso {X Y : SSet.{u}} (e : X ≅ Y) (h : IsContractibleKan X) :
    IsContractibleKan Y := fun n β ↦ by
  obtain ⟨σ, hσ⟩ := h n (β ≫ e.inv)
  exact ⟨σ ≫ e.hom, by rw [← Category.assoc, hσ, Category.assoc, e.inv_hom_id, Category.comp_id]⟩

variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
  {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
  {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
  {ℓ : LInfAlgebroid 𝓜.toGrModule} (hℓ : ∀ x, ℓ.q (ι 𝓜.gr x) = 𝓜.d x)
  (hinj : ∀ x, (∀ a, ℓ.Q a (ι 𝓜.gr x) = 0) → x = 0) {p : W →ₗ[A] M} {p' : W' →ₗ[A] M}
  (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
  (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p')

include hinj in
/-- **The maps to a target with injective anchor.** Let `ℓ` be an `L∞`-algebroid in which an element
with zero anchor is zero. If there is an `L∞`-morphism `P` from `s` to `ℓ`, then the space of all
`L∞`-morphisms from `s` to `ℓ` is a point: its only simplex in each degree is the scalar extension
of `P`. -/
theorem nonempty_unique_mapSSet (P : LInfHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid)
    (a : SimplexCategoryᵒᵖ) : Nonempty (Unique ((mapSSet hs hℓ).obj a)) :=
  ⟨⟨⟨(P.exists_tensor (hs := hs) (hs' := hℓ)).choose⟩, fun F ↦ LInfHom.eq_of_injective_anchor
    (fun _ hy ↦ ℓ.eq_zero_of_tensor_Q_eq_zero hℓ hinj fun a ↦ hy (tm _ 𝓐 1 a)) F _⟩⟩

include hℓ hinj hp hp' in
/-- Over a target with injective anchor, the mapping space is the space of comparisons. -/
theorem nonempty_homSSet_iso_mapSSet : Nonempty (homSSet hs hs' 𝓜 p p' ≅ mapSSet hs hs') :=
  ⟨NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun F := F.F
      invFun F := ⟨F, F.lmap_eq_of_injective_anchor hℓ hinj hp hp'⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl⟩

include hℓ hinj hp hp' in
/-- **Contractibility of the mapping space.** Let `𝓐` have no nonzero elements of negative degree.
Let `p` and `p'` be strict morphisms from `s` and `s'` to an `L∞`-algebroid `ℓ` in which an element
with zero anchor is zero. Let `p'` be surjective, let the kernel of `p'` be acyclic for a finite
filtration, and let `s` be graded projective with generators in degrees which are bounded above.
Then the space of all `L∞`-morphisms from `s` to `s'` is a contractible Kan complex. -/
theorem isContractibleKan_mapSSet (h𝓐 : 𝓐.IsNonneg) (𝓔 : DualBasis 𝓦.toGrModule)
    (h𝓔 : 𝓔.BoundedAbove) (hp'' : Function.Surjective p') {𝓝 : FilModule 𝓐 W'}
    (h𝓝 : IsAcyclicKernel 𝓦' p' 𝓝) : IsContractibleKan (mapSSet hs hs') :=
  let ⟨e⟩ := nonempty_homSSet_iso_mapSSet hs hs' hℓ hinj hp hp'
  (isContractibleKan_homSSet h𝓐 𝓔 h𝓔 hs hs' hℓ hp hp' hp'' h𝓝).of_iso e

end Space

/-! ### The algebroid of all derivations -/

section Derivations

variable {k A W : Type*} [CommRing k] [CommRing A] [Algebra k A]
variable [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W}

namespace PreLInfAlgebroid

/-- The higher anchor of an `L∞`-algebroid over an algebra in degree zero: the value on the word `c`
is the derivation `f ↦ Q f c`. On one letter this is the anchor. -/
noncomputable def higherAnchor (s : PreLInfAlgebroid 𝓦) : GSym 𝓦.gr →ₗ[k] Derivation k A A where
  toFun c := .mk' (s.Q.flip c) fun f g ↦ by
    have h := s.Q_mul (Cdga.mem_ofComm_gr_zero f) (Cdga.mem_ofComm_gr_zero g) c
    rw [zero_mul, Int.negOnePow_zero, one_smul, one_smul, add_comm] at h
    exact h
  map_add' _ _ := Derivation.ext fun f ↦ map_add (s.Q f) _ _
  map_smul' _ _ := Derivation.ext fun f ↦ map_smul (s.Q f) _ _

theorem higherAnchor_apply (s : PreLInfAlgebroid 𝓦) (c : GSym 𝓦.gr) (f : A) :
    s.higherAnchor c f = s.Q f c := rfl

theorem higherAnchor_ι (s : PreLInfAlgebroid 𝓦) (x : W) : s.higherAnchor (ι _ x) = s.anchor x := rfl

/-- The anchor and the higher anchors as a map to a module `L` which contains their values. -/
noncomputable def anchorMap (s : PreLInfAlgebroid 𝓦) {L : Submodule A (Derivation k A A)}
    (hs : ∀ c, s.higherAnchor c ∈ L) : GSym 𝓦.gr →ₗ[k] L where
  toFun c := ⟨s.higherAnchor c, hs c⟩
  map_add' _ _ := Subtype.ext (map_add s.higherAnchor _ _)
  map_smul' _ _ := Subtype.ext (map_smul s.higherAnchor _ _)

/-- **The anchors form a morphism.** Let `L` be a closed module of derivations which contains the
values of the anchor and of the higher anchors of `s`. Then these anchors are the Taylor
coefficients of an `L∞`-morphism from `s` to `L`. -/
noncomputable def anchorHom [Algebra ℚ k] (s : PreLInfAlgebroid 𝓦)
    {L : Submodule A (Derivation k A A)} (hL : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L)
    (hs : ∀ c, s.higherAnchor c ∈ L) :
    LInfHom s (LInfAlgebroid.ofDerivations L hL).toPreLInfAlgebroid :=
  have one : s.anchorMap hs 1 = 0 := Subtype.ext (Derivation.ext fun f ↦ s.Q_one f)
  have homog : IsHomog (GSym.gr 𝓦.gr) (DGModule.ofDerivations L).gr 0 (s.anchorMap hs) :=
    fun i c hc ↦ DGModule.mem_ofDerivations_gr.2 <| or_iff_not_imp_left.2 fun hi ↦
      Subtype.ext (Derivation.ext fun f ↦ s.Q_eq_zero_of_ne f (by simpa using hi) hc)
  .ofInjectiveAnchor (LInfAlgebroid.eq_zero_of_ofDerivations_Q L hL) (s.anchorMap hs) one homog
    (fun i g hg x c ↦ by
      rcases Cdga.mem_ofComm_gr.1 hg with rfl | rfl
      · refine Subtype.ext (Derivation.ext fun f ↦ ?_)
        have := s.isLin_Q (Cdga.mem_ofComm_gr_zero f) (Cdga.mem_ofComm_gr_zero g) x c
        rw [mul_zero, Int.negOnePow_zero, one_smul] at this ⊢
        exact this
      · rw [zero_smul, map_zero, zero_mul, map_zero, zero_smul, smul_zero])
    fun f c ↦ by
      rw [(LInfAlgebroid.strictAnchor_ofDerivations L hL).Q_apply, letter_expo homog one,
        LInfAlgebroid.ofDerivations_Q_ι]
      exact ((congrArg (· + _) (smul_zero _)).trans (zero_add _)).symm

theorem coe_anchorHom_F [Algebra ℚ k] (s : PreLInfAlgebroid 𝓦)
    {L : Submodule A (Derivation k A A)} (hL : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L)
    (hs : ∀ c, s.higherAnchor c ∈ L) (c : GSym 𝓦.gr) :
    ((s.anchorHom hL hs).F c : Derivation k A A) = s.higherAnchor c := rfl

end PreLInfAlgebroid

end Derivations

end HolFol
