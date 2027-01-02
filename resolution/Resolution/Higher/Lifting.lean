module

public import HolFol.Composition
public import HolFol.Expo
public import Resolution.Higher.Projection

/-!
# Lifting of `L∞`-morphisms with weights

An `L∞`-morphism has weight zero if all its Taylor coefficients preserve the total weight. The
lifting theorem for `L∞`-morphisms says that an `L∞`-morphism from a complex of projective modules
lifts through a strict surjection with acyclic kernel. If the brackets of the two structures have
weight zero, if the kernel of the surjection is a graded submodule, and if the morphism maps words
of given weight to the images of elements of the same weight, then the lift can be chosen with
weight zero (`IsWeightedLift.exists_lift`).

The construction proceeds by the number of inputs. In each step the new Taylor coefficient solves a
linear equation whose right hand side has weight zero, so that its component of weight zero is also
a solution.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym TensorProduct

namespace Resolution

/-! ### The weight of a map of coalgebras -/

section Words

variable {k : Type*} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W]
  {𝒲 𝒰 : ℤ → Submodule k W}
  {M : Type*} [AddCommGroup M] [Module k M] {ℳ 𝒱 : ℤ → Submodule k M}
  {N : Type*} [AddCommGroup N] [Module k N] {𝒩 : ℤ → Submodule k N}

/-- The composition of maps of weights `e` and `e'` has the weight `e + e'`. -/
theorem HasWeight.comp {e e' : ℤ} {g : GSym ℳ →ₗ[k] N} (hg : HasWeight ℳ 𝒱 𝒩 e' g)
    {T : GSym 𝒲 →ₗ[k] GSym ℳ} (hT : HasWeight 𝒲 𝒰 (wordWeight ℳ 𝒱) e T) :
    HasWeight 𝒲 𝒰 𝒩 (e + e') (g ∘ₗ T) := fun D c hc ↦ by
  rw [← add_assoc]
  exact hg _ _ (hT D c hc)

/-- The total weight of a product of words is the sum of the total weights. -/
theorem mul_mem_wordWeight {D D' : ℤ} {c c' : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D)
    (hc' : c' ∈ wordWeight 𝒲 𝒰 D') : c * c' ∈ wordWeight 𝒲 𝒰 (D + D') := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    induction h with
    | one => simpa using hc'
    | cons hx hx' _ ih => rw [mul_assoc, add_assoc]; exact ι_mul_mem_wordWeight_of_mem hx hx' ih

/-- A linear map of degree zero that preserves the weights of the letters preserves the total weight
of the words. -/
theorem map_mem_wordWeight {f : W →ₗ[k] M} (hf : ∀ i, ∀ x ∈ 𝒲 i, f x ∈ ℳ i)
    (hf' : ∀ d, ∀ x ∈ 𝒰 d, f x ∈ 𝒱 d) {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    GSym.map f hf c ∈ wordWeight ℳ 𝒱 D := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    induction h with
    | one => rw [map_one]; exact one_mem_wordWeight
    | cons hx hx' _ ih =>
      rw [GSym.map_ι_mul]
      exact ι_mul_mem_wordWeight_of_mem (hf _ _ hx) (hf' _ _ hx') ih

/-- A product of letters that are homogeneous for both gradings lies in the part `ar 𝒲 n` of the
words with `n` letters, for some `n`. -/
theorem WeightedWord.exists_mem_ar {D : ℤ} {c : GSym 𝒲} (hc : WeightedWord 𝒲 𝒰 D c) :
    ∃ n, c ∈ ar 𝒲 n := by
  induction hc with
  | one => exact ⟨0, one_mem_wt _⟩
  | cons hx _ _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, ι_mul_mem_ar hx hn⟩

/-- The part of arity zero of a word of total weight `D ≠ 0` is zero. -/
theorem counit_eq_zero_of_mem_wordWeight {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D)
    (hD : D ≠ 0) : counit 𝒲 c = 0 := by
  induction hc using Submodule.span_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | mem c h =>
    cases h with
    | one => exact absurd rfl hD
    | cons => exact counit_ι_mul _ _

/-- The part of arity zero of a word of total weight `D`, as a multiple of the unit of `GSym ℳ`, has
the total weight `D`. -/
theorem counit_smul_one_mem_wordWeight {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D) :
    counit 𝒲 c • (1 : GSym ℳ) ∈ wordWeight ℳ 𝒱 D := by
  obtain rfl | hD := eq_or_ne D 0
  · exact Submodule.smul_mem _ _ one_mem_wordWeight
  · rw [counit_eq_zero_of_mem_wordWeight hc hD, zero_smul]
    exact zero_mem _

variable [Decomposition 𝒲]

/-- To show that a sum over the terms of the coproduct of a word of total weight `D` lies in a
submodule, it is enough to consider pairs of words whose total weights add up to `D`. -/
theorem lift_comul_mem_wordWeight {D : ℤ} {c : GSym 𝒲} (hc : c ∈ wordWeight 𝒲 𝒰 D)
    (Φ : GSym 𝒲 →ₗ[k] GSym 𝒲 →ₗ[k] N) (S : Submodule k N)
    (h : ∀ d e, d + e = D → ∀ a ∈ wordWeight 𝒲 𝒰 d, ∀ b ∈ wordWeight 𝒲 𝒰 e, Φ a b ∈ S) :
    TensorProduct.lift Φ (comul c) ∈ S := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
  | mem c hc =>
    induction hc generalizing Φ with
    | one =>
      rw [comul_one, TensorProduct.lift.tmul]
      exact h 0 0 rfl _ one_mem_wordWeight _ one_mem_wordWeight
    | @cons i d D x c hx hx' hc ih =>
      have key : TensorProduct.lift Φ (comul (ι 𝒲 x * c)) = TensorProduct.lift
          (Φ ∘ₗ mulι x + Φ.compl₂ (mulι x) ∘ₗ sg (gr 𝒲) i) (comul c) := by
        rw [comul_ι_mul, ← LinearMap.comp_apply]
        refine LinearMap.congr_fun (TensorProduct.ext' fun a b ↦ ?_) _
        simp [comulStep_tmul hx]
      rw [key]
      refine ih _ fun d' e hd a ha b hb ↦ ?_
      refine add_mem (h (d + d') e (by rw [← hd, add_assoc]) _
        (ι_mul_mem_wordWeight_of_mem hx hx' ha) _ hb) ?_
      exact h d' (d + e) (by rw [← hd]; ring) _ (sg_mem_wordWeight i ha) _
        (ι_mul_mem_wordWeight_of_mem hx hx' hb)

/-- The powers for the convolution of a map that preserves the total weight preserve it. -/
theorem HasWeight.convPow {f : GSym 𝒲 →ₗ[k] GSym ℳ} (hf : HasWeight 𝒲 𝒰 (wordWeight ℳ 𝒱) 0 f)
    (j : ℕ) : HasWeight 𝒲 𝒰 (wordWeight ℳ 𝒱) 0 (GSym.convPow f j) := by
  induction j with
  | zero =>
    intro D c hc
    rw [add_zero]
    have := counit_smul_one_mem_wordWeight (ℳ := ℳ) (𝒱 := 𝒱) hc
    rwa [← Algebra.algebraMap_eq_smul_one] at this
  | succ j ih =>
    intro D c hc
    rw [add_zero]
    have e : LinearMap.mul' k (GSym ℳ) ∘ₗ TensorProduct.map f (GSym.convPow f j) =
        TensorProduct.lift ((LinearMap.mul k (GSym ℳ)).compl₂ (GSym.convPow f j) ∘ₗ f) :=
      TensorProduct.ext' fun a b ↦ rfl
    refine (congrArg (· ∈ wordWeight ℳ 𝒱 D) (LinearMap.congr_fun e (comul c))).mpr ?_
    refine lift_comul_mem_wordWeight hc _ _ fun d d' hd a ha b hb ↦ ?_
    have ha' := hf d a ha
    have hb' := ih d' b hb
    rw [add_zero] at ha' hb'
    exact hd ▸ mul_mem_wordWeight ha' hb'

/-- **The weight of a map of coalgebras.** If the Taylor coefficients `F` preserve the total weight,
then so does the map of coalgebras `expo F`. -/
theorem HasWeight.expo [Algebra ℚ k] [Decomposition ℳ] [Decomposition 𝒱] (h : Compatible ℳ 𝒱)
    {F : GSym 𝒲 →ₗ[k] M} (hF : HasWeight 𝒲 𝒰 𝒱 0 F) (hF1 : F 1 = 0) :
    HasWeight 𝒲 𝒰 (wordWeight ℳ 𝒱) 0 (GSym.expo (ℳ := ℳ) F) := by
  have hι : HasWeight 𝒲 𝒰 (wordWeight ℳ 𝒱) 0 (ι ℳ ∘ₗ F) := fun D c hc ↦ by
    have := ι_mul_mem_wordWeight h (hF D c hc) one_mem_wordWeight
    rwa [mul_one, add_zero (D + 0)] at this
  intro D c hc
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c hc =>
    obtain ⟨n, hn⟩ := hc.exists_mem_ar
    rw [expo_apply_of_mem hF1 (Nat.lt_succ_self n) hn]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (hι.convPow j D c (Submodule.subset_span hc))

end Words

/-! ### The lifting theorem -/

section Lift

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The weights `𝒰` of a graded module over a dg algebra are compatible with the degrees and with
the weights `𝒜` of the coefficients: the weight of a product `a • x` is the sum of the weights. -/
structure IsWeightedModule (𝒜 : ℤ → Submodule k A) (𝓦 : GrModule 𝓐 W) (𝒰 : ℤ → Submodule k W)
    [Decomposition 𝒰] : Prop where
  compatible : Compatible 𝓦.gr 𝒰
  smul_mem : ∀ {d e a x}, a ∈ 𝒜 d → x ∈ 𝒰 e → a • x ∈ 𝒰 (d + e)

variable {𝒜 : ℤ → Submodule k A} {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰]
  {𝒰' : ℤ → Submodule k W'} [Decomposition 𝒰']

omit [IsScalarTower k A W] in
/-- If the brackets of a structure preserve the total weight, then so does the differential of the
complex. -/
theorem d_mem_of_hasWeight {𝓦 : DGModule 𝓐 W} (h : Compatible 𝓦.gr 𝒰)
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    (hsw : HasWeight 𝓦.gr 𝒰 𝒰 0 s.q) {d : ℤ} {x : W} (hx : x ∈ 𝒰 d) : 𝓦.d x ∈ 𝒰 d := by
  have := hsw _ _ (ι_mul_mem_wordWeight h hx one_mem_wordWeight)
  rwa [mul_one, hs, add_zero, add_zero] at this

variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : GrModule 𝓐 M}
  {s : LInfAlgebroid 𝓦.toGrModule} {s' : LInfAlgebroid 𝓦'.toGrModule} {ℓ : LInfAlgebroid 𝓜}
  {p : W' →ₗ[A] M}

omit [IsScalarTower k A W] in
/-- If a linear map `F` lifts `P` through `p`, then its component of weight zero also lifts `P`,
provided that the kernel of `p` is graded by the weights and that `P` maps words of given weight to
the images of elements of this weight. -/
private theorem lifting_weightProj (h : Compatible 𝓦.gr 𝒰)
    (ker : ∀ x, p x = 0 → ∀ D, p (decompose 𝒰' x D : W') = 0) {P : GSym 𝓦.gr →ₗ[k] M}
    (lift : ∀ D, ∀ c ∈ wordWeight 𝓦.gr 𝒰 D, ∃ y ∈ 𝒰' D, p y = P c) {F : GSym 𝓦.gr →ₗ[k] W'}
    (hF : ∀ c, p (F c) = P c) (c : GSym 𝓦.gr) : p (weightProj h 𝒰' 0 F c) = P c := by
  refine LinearMap.congr_fun (f := p.restrictScalars k ∘ₗ weightProj h 𝒰' 0 F) (g := P)
    (hom_ext_wordWeight h fun D c hc ↦ ?_) c
  obtain ⟨y, hy, e⟩ := lift D c hc
  have zero := ker (F c - y) (by rw [map_sub, hF, e, sub_self]) D
  rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, map_sub,
    decompose_of_mem_same _ hy, sub_eq_zero] at zero
  rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, weightProj_apply h hc, add_zero, zero,
    e]

omit [IsScalarTower k A W] [IsScalarTower k A W'] [IsScalarTower k A M] in
/-- A lift without the constant term is a partial lift for the words without letters. -/
private theorem lifting_isPartialLift_zero [Algebra ℚ k] {P F}
    (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0) (hF' : IsLin 𝓦.toGrModule 0 F)
    (hp : ∀ c, p (F c) = P c) : LInfHom.IsPartialLift s s' p P 0 F := by
  refine ⟨hF, hF1, hF', hp, fun r hr c hc ↦ ?_⟩
  obtain rfl : r = 0 := by omega
  rw [eq_counit_smul_one hc, map_smul, defect, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, expo_one hF1, s'.q_one, coder_one, s.q_one, map_zero, map_zero, sub_self,
    smul_zero]

variable (𝒜 𝒰 𝒰' s s' p) in
/-- The data of the lifting theorem have compatible weights: the weights of the two modules are
compatible with the degrees and with the weights of the coefficients, the brackets of the two
structures have weight zero, the kernel of `p` is graded by the weights, and `P` maps words of given
total weight to the images under `p` of elements of this weight. -/
structure IsWeightedLift (P : GSym 𝓦.gr →ₗ[k] M) : Prop where
  /-- Every homogeneous coefficient is a sum of coefficients that also have a weight. -/
  span : ∀ i, 𝓐.gr i ≤ ⨆ d, 𝓐.gr i ⊓ 𝒜 d
  source : IsWeightedModule 𝒜 𝓦.toGrModule 𝒰
  target : IsWeightedModule 𝒜 𝓦'.toGrModule 𝒰'
  source_q : HasWeight 𝓦.gr 𝒰 𝒰 0 s.q
  target_q : HasWeight 𝓦'.gr 𝒰' 𝒰' 0 s'.q
  ker : ∀ x, p x = 0 → ∀ D, p (decompose 𝒰' x D : W') = 0
  lift : ∀ D, ∀ c ∈ wordWeight 𝓦.gr 𝒰 D, ∃ y ∈ 𝒰' D, p y = P c

/-- One step of the construction of a lift of weight zero. -/
private theorem IsWeightedLift.exists_step [Algebra ℚ k]
    {P : LInfHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid}
    (hw : IsWeightedLift 𝒜 𝒰 𝒰' s s' p P.F) (h𝓐 : 𝓐.IsNonneg) (𝓑 : DualBasis 𝓦.toGrModule)
    (h𝓑 : 𝓑.BoundedAbove) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p) {𝓝 : FilModule 𝓐 W'}
    (h𝓝 : IsAcyclicKernel 𝓦' p 𝓝) {n : ℕ} {F : GSym 𝓦.gr →ₗ[k] W'}
    (hF : LInfHom.IsPartialLift s s' p P.F n F) (hFw : HasWeight 𝓦.gr 𝒰 𝒰' 0 F) :
    ∃ F', LInfHom.IsPartialLift s s' p P.F (n + 1) F' ∧ HasWeight 𝓦.gr 𝒰 𝒰' 0 F' ∧
      VanishLE n (F' - F) := by
  obtain ⟨F', hF', hFF⟩ := hF.exists_step h𝓐 𝓑 h𝓑 hs hs' hp h𝓝
  let h := hw.source.compatible
  let t := F' - F
  have hFt : F' = F + t := (add_sub_cancel _ _).symm
  have hG : weightProj h 𝒰' 0 F' = F + weightProj h 𝒰' 0 t := by
    rw [hFt, map_add, weightProj_eq_self h hFw]
  have ht : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 t := hF'.isHomog.sub hF.isHomog
  have ht0 : VanishLE n (weightProj h 𝒰' 0 t) := vanishLE_weightProj h hFF
  refine ⟨weightProj h 𝒰' 0 F', ⟨isHomog_weightProj h hw.target.compatible hF'.isHomog, ?_,
    isLin_weightProj h hw.span hw.source.smul_mem hw.target.smul_mem hF'.isLin 0,
    lifting_weightProj h hw.ker hw.lift hF'.lift, fun r hr c hc ↦ ?_⟩,
    hasWeight_weightProj h 0 F', by rwa [hG, add_sub_cancel_left]⟩
  · rw [weightProj_apply h one_mem_wordWeight, hF'.map_one]
    simp
  · -- the equation for `F'` on the word `c`, projected to the weight of `c`
    have key : (⨆ D, wordWeight 𝓦.gr 𝒰 D ⊓ ar 𝓦.gr r) ≤
        LinearMap.ker (defect s s' (weightProj h 𝒰' 0 F')) := by
      refine iSup_le fun D b hb ↦ LinearMap.mem_ker.mpr ?_
      have hder : der 𝓦.d b ∈ wordWeight 𝓦.gr 𝒰 D :=
        der_mem_wordWeight h (m := 1) (fun _ _ hx ↦ 𝓦.d_mem hx)
          (fun _ _ hx ↦ d_mem_of_hasWeight h hs hw.source_q hx) hb.1
      have hD : defect s s' F b ∈ 𝒰' D := by
        have h₁ := hw.target_q.comp (hFw.expo hw.target.compatible hF.map_one) D b hb.1
        have h₂ := hFw.comp (hw.source_q.coder h s.isHomog_q) D b hb.1
        rw [add_zero, add_zero] at h₁ h₂
        exact sub_mem h₁ h₂
      have zero := hF'.vanish r hr b hb.2
      rw [hFt, defect_add s s' hF.isHomog hF.map_one hs hs' ht hFF hr hb.2] at zero
      have zero' := congrArg (fun x ↦ (decompose 𝒰' x D : W')) zero
      simp only [decompose_sub, decompose_add, DirectSum.sub_apply, DirectSum.add_apply,
        AddSubgroupClass.coe_sub, Submodule.coe_add, decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero] at zero'
      rw [decompose_of_mem_same _ hD, ← map_decompose_of_homog (𝒳 := 𝒰') (f := 𝓦'.d)
        fun i x hx ↦ d_mem_of_hasWeight hw.target.compatible hs' hw.target_q hx] at zero'
      rw [hG, defect_add s s' hF.isHomog hF.map_one hs hs'
        (isHomog_weightProj h hw.target.compatible ht) ht0 hr hb.2, weightProj_apply h hb.1,
        weightProj_apply h hder, add_zero]
      exact zero'
    exact key (mem_iSup_wordWeight h _ hc)

/-- **Lifting of `L∞`-morphisms with weights.** Let `𝓐` have no nonzero elements of negative degree.
Let `p : 𝓦' → 𝓜` be a strict surjective morphism of `L∞`-algebroids whose kernel is acyclic for a
finite filtration, let `𝓦` be graded projective with generators in degrees that are bounded above,
and let `P : 𝓦 → 𝓜` be an `L∞`-morphism. If the data have compatible weights, then `P` lifts to an
`L∞`-morphism `𝓦 → 𝓦'` whose Taylor coefficients have weight zero. -/
theorem IsWeightedLift.exists_lift [Algebra ℚ k]
    {P : LInfHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid}
    (hw : IsWeightedLift 𝒜 𝒰 𝒰' s s' p P.F) (h𝓐 : 𝓐.IsNonneg) (𝓑 : DualBasis 𝓦.toGrModule)
    (h𝓑 : 𝓑.BoundedAbove) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : Function.Surjective p) {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p 𝓝) :
    ∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid, (∀ c, p (F.F c) = P.F c) ∧
      HasWeight 𝓦.gr 𝒰 𝒰' 0 F.F := by
  let h := hw.source.compatible
  let Good (n : ℕ) (F : GSym 𝓦.gr →ₗ[k] W') : Prop :=
    LInfHom.IsPartialLift s s' p P.F n F ∧ HasWeight 𝓦.gr 𝒰 𝒰' 0 F
  obtain ⟨F₀, hF₀⟩ : ∃ F₀, Good 0 F₀ := by
    obtain ⟨F, hF⟩ := LInfHom.exists_isPartialLift_zero 𝓑 hp hp' P
    refine ⟨weightProj h 𝒰' 0 F, lifting_isPartialLift_zero
      (isHomog_weightProj h hw.target.compatible hF.isHomog) ?_
      (isLin_weightProj h hw.span hw.source.smul_mem hw.target.smul_mem hF.isLin 0)
      (lifting_weightProj h hw.ker hw.lift hF.lift), hasWeight_weightProj h 0 F⟩
    rw [weightProj_apply h one_mem_wordWeight, hF.map_one]
    simp
  have step : ∀ (n : ℕ) (F : GSym 𝓦.gr →ₗ[k] W'), Good n F →
      ∃ F', Good (n + 1) F' ∧ VanishLE n (F' - F) := fun n F hF ↦ by
    obtain ⟨F', h₁, h₂, h₃⟩ := hw.exists_step h𝓐 𝓑 h𝓑 hs hs' hp h𝓝 hF.1 hF.2
    exact ⟨F', ⟨h₁, h₂⟩, h₃⟩
  choose! g hg hg' using step
  let f : ℕ → GSym 𝓦.gr →ₗ[k] W' := fun n ↦ Nat.rec F₀ (fun n F ↦ g n F) n
  have hf : ∀ n, Good n (f n) := fun n ↦ by
    induction n with
    | zero => exact hF₀
    | succ n ih => exact hg n _ ih
  have hf' : ∀ m n, m ≤ n → ∀ c ∈ ar 𝓦.gr m, f n c = f m c := fun m n hmn c hc ↦ by
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih =>
      have := hg' n _ (hf n) m hmn c hc
      rw [LinearMap.sub_apply, sub_eq_zero] at this
      exact this.trans ih
  -- the limit of the partial lifts
  have hh : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 (glue f) := isHomog_glue fun n ↦ (hf n).1.isHomog
  have h1 : glue f (1 : GSym 𝓦.gr) = 0 := by rw [glue_apply _ (one_mem_wt _), (hf 0).1.map_one]
  have hD : defect s s' (glue f) = 0 := hom_ext_ar fun n c hc ↦ by
    have hv : VanishLE n (glue f - f n) := fun r hr c hc ↦ by
      rw [LinearMap.sub_apply, glue_apply _ hc, hf' r n hr c hc, sub_self]
    have h := defect_add s s' (hf n).1.isHomog (hf n).1.map_one hs hs' (hh.sub (hf n).1.isHomog)
      hv (Nat.le_succ n) hc
    rw [add_sub_cancel, (hf n).1.vanish n le_rfl c hc, hv n le_rfl c hc,
      hv n le_rfl _ (der_mem_ar _ hc), map_zero, add_zero, sub_zero] at h
    rw [h, LinearMap.zero_apply]
  have hF := lifting_isPartialLift_zero (s := s) (s' := s') (P := P.F) (p := p) hh h1
    (IsLin.glue fun n ↦ (hf n).1.isLin) fun c ↦ by
      refine LinearMap.congr_fun (f := p.restrictScalars k ∘ₗ glue f) (g := P.F)
        (hom_ext_ar fun n c hc ↦ ?_) c
      rw [LinearMap.comp_apply, glue_apply _ hc]
      exact (hf n).1.lift c
  refine ⟨⟨glue f, h1, hh, hF.isLin, fun c ↦ ?_, hF.map_Q hp⟩, hF.lift, fun D c hc ↦ ?_⟩
  · have := LinearMap.congr_fun hD c
    rwa [defect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.zero_apply, sub_eq_zero] at this
  · change glue f c ∈ 𝒰' (D + 0)
    induction hc using Submodule.span_induction with
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
    | mem c hc =>
      obtain ⟨n, hn⟩ := hc.exists_mem_ar
      rw [glue_apply _ hn]
      exact (hf n).2 D c (Submodule.subset_span hc)

end Lift

end Resolution
