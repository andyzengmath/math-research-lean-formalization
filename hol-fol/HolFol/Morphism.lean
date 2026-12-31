module

public import HolFol.Transfer
public import HolFol.Expo

/-!
# `L∞`-morphisms and the lifting theorem

An `L∞`-morphism `𝓦 → 𝓜` of `L∞`-algebroids over the same dg algebra is given by one linear map
`F : GSym 𝓦.gr → M` of degree zero, whose restriction to words with `n` letters is the `n`-ary
Taylor coefficient. The main result `HolFol.LInfHom.exists_lift` is about `L∞`-morphisms from a
graded projective `L∞`-algebroid whose generators have degrees which are bounded above. They lift
through strict surjections with a kernel which is acyclic for a finite filtration. For the morphism
`p` of an adapted resolution this is the existence of comparisons in Theorem
`thm:adapted-independence`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- An `L∞`-morphism from `s` to `t`, linear over the graded algebra and compatible with the
anchors. The map `F` contains all Taylor coefficients, and `expo F` is the corresponding map of
coalgebras. -/
structure LInfHom {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} (s : PreLInfAlgebroid 𝓦)
    (t : PreLInfAlgebroid 𝓜) where
  /-- The sum of the Taylor coefficients. -/
  F : GSym 𝓦.gr →ₗ[k] M
  F_one : F 1 = 0
  isHomog_F : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 F
  isLin_F : IsLin 𝓦 0 F
  /-- The map of coalgebras commutes with the coderivations. -/
  map_q : ∀ c, t.q (expo F c) = F (coder s.q c)
  /-- The morphism is compatible with the anchors. -/
  map_Q : ∀ a c, s.Q a c = t.Q a (expo F c)

omit [IsScalarTower k A W] [IsScalarTower k A M] in
/-- An `L∞`-morphism is determined by its Taylor coefficients. -/
@[ext]
theorem LInfHom.ext {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {s : PreLInfAlgebroid 𝓦}
    {t : PreLInfAlgebroid 𝓜} {F G : LInfHom s t} (h : F.F = G.F) : F = G := by
  cases F
  cases G
  dsimp only at h
  subst h
  rfl

omit [Algebra ℚ k] in
theorem IsStrictHom.isHomog_comp_letter {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M}
    {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} {p : W →ₗ[A] M} (hp : IsStrictHom s t p) :
    IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 0 (p.restrictScalars k ∘ₗ letter 𝓦.gr) := fun i c hc ↦
  hp.map_mem _ _ (isHomog_letter i c hc)

omit [Algebra ℚ k] in
/-- A linear map over the graded algebra, extended by zero to words with more than one letter, is
multilinear. -/
theorem isLin_comp_letter {𝓦 : GrModule 𝓐 W} (p : W →ₗ[A] M) :
    IsLin 𝓦 0 (p.restrictScalars k ∘ₗ letter 𝓦.gr) := fun i a _ x c ↦ by
  rw [zero_mul, Int.negOnePow_zero, one_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    letter_ι_mul, letter_ι_mul, LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply,
    smul_comm, LinearMap.map_smul]

/-- A strict morphism is an `L∞`-morphism whose Taylor coefficients of arity at least two are
zero. -/
noncomputable def IsStrictHom.toLInfHom {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M}
    {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} {p : W →ₗ[A] M} (hp : IsStrictHom s t p) :
    LInfHom s t where
  F := p.restrictScalars k ∘ₗ letter 𝓦.gr
  F_one := by simp
  isHomog_F := hp.isHomog_comp_letter
  isLin_F := isLin_comp_letter p
  map_q c := by
    rw [expo_comp_letter _ hp.map_mem, LinearMap.comp_apply, letter_coder]
    exact (hp.map_q c).symm
  map_Q a c := by rw [expo_comp_letter _ hp.map_mem]; exact hp.map_Q a c

section Insertion

variable {V U X Z : Type*} [AddCommGroup V] [Module k V] {𝒱 : ℤ → Submodule k V} [Decomposition 𝒱]
variable [AddCommGroup U] [Module k U] {𝒰 : ℤ → Submodule k U} [Decomposition 𝒰]
variable [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]

omit [Algebra ℚ k] in
/-- The operation `ins` is compatible with differences in its first argument. -/
theorem LInfHom.ins_sub_left (f g : GSym 𝒱 →ₗ[k] X) (b : X →ₗ[k] GSym 𝒱 →ₗ[k] Z) (c : GSym 𝒱) :
    ins (f - g) b c = ins f b c - ins g b c := by
  have h : TensorProduct.lift (b ∘ₗ (f - g)) =
      TensorProduct.lift (b ∘ₗ f) - TensorProduct.lift (b ∘ₗ g) :=
    TensorProduct.ext' fun u v ↦ by simp
  exact LinearMap.congr_fun h (comul c)

omit [Decomposition 𝒰] in
/-- On words of the lowest arity on which `f` does not vanish, the coderivation along `expo F` which
is determined by `f` is `f`. -/
theorem LInfHom.ins_apply_of_vanishLE {F f : GSym 𝒱 →ₗ[k] U} (hF1 : F 1 = 0) {n : ℕ}
    (hf : VanishLE n f) {c : GSym 𝒱} (hc : c ∈ ar 𝒱 (n + 1)) :
    ins f ((mulι (𝒲 := 𝒰)).compl₂ (expo F)) c = ι 𝒰 (f c) :=
  ins_mulι_compl₂_of_vanishLE (expo_one hF1) hf hc

end Insertion

section Defect

variable {𝓦 : GrModule 𝓐 W} {𝓦' : GrModule 𝓐 W'} (s : LInfAlgebroid 𝓦) (s' : LInfAlgebroid 𝓦')
  {F : GSym 𝓦.gr →ₗ[k] W'}

/-- The defect of the equation for an `L∞`-morphism. -/
noncomputable def defect (F : GSym 𝓦.gr →ₗ[k] W') : GSym 𝓦.gr →ₗ[k] W' :=
  s'.q ∘ₗ expo F - F ∘ₗ coder s.q

omit [IsScalarTower k A W] [IsScalarTower k A W'] in
theorem isHomog_defect (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0) :
    IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 1 (defect s s' F) := by
  refine .sub ?_ ?_
  · have h := s'.isHomog_q.comp (isHomog_expo hF hF1)
    rwa [zero_add] at h
  · have h := hF.comp (isHomog_coder s.isHomog_q)
    rwa [add_zero] at h

omit [IsScalarTower k A W] [IsScalarTower k A W'] in
/-- The two coalgebra maps differ by the coderivation along `expo F` which is determined by the
defect. -/
theorem coder_expo_sub (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0) (c : GSym 𝓦.gr) :
    coder s'.q (expo F c) - expo F (coder s.q c) =
      ins (defect s s' F) ((mulι (𝒲 := 𝓦'.gr)).compl₂ (expo F)) c := by
  rw [coder_expo hF hF1, expo_coder hF hF1 s.isHomog_q s.q_one, defect, LInfHom.ins_sub_left]

omit [Algebra ℚ k] [IsScalarTower k A W] in
/-- The coderivation of an `L∞`-algebroid has square zero. -/
theorem LInfAlgebroid.coder_coder (c : GSym 𝓦.gr) : coder s.q (coder s.q c) = 0 := by
  have h : s.q ∘ₗ coder s.q = 0 := LinearMap.ext s.jacobi
  rw [← LinearMap.comp_apply, coder_comp_coder s.isHomog_q s.q_one, h, coder_zero,
    LinearMap.zero_apply]

omit [IsScalarTower k A W] [IsScalarTower k A W'] in
/-- The Bianchi identity for the defect. -/
theorem defect_bianchi (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0) (c : GSym 𝓦.gr) :
    s'.q (ins (defect s s' F) ((mulι (𝒲 := 𝓦'.gr)).compl₂ (expo F)) c) +
      defect s s' F (coder s.q c) = 0 := by
  rw [← coder_expo_sub s s' hF hF1, map_sub, s'.jacobi, defect, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, s.coder_coder, map_zero]
  abel

omit [IsScalarTower k A W] [IsScalarTower k A W'] in
/-- The part of lowest arity of the defect is closed. -/
theorem defect_closed (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0) {δ : W →ₗ[k] W}
    {δ' : W' →ₗ[k] W'} (hs : ∀ x, s.q (ι 𝓦.gr x) = δ x) (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = δ' x) {n : ℕ}
    (hn : VanishLE n (defect s s' F)) {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr (n + 1)) :
    δ' (defect s s' F c) + defect s s' F (der δ c) = 0 := by
  have h := defect_bianchi s s' hF hF1 c
  rwa [LInfHom.ins_apply_of_vanishLE hF1 hn hc, hs', hn.comp_coder s.q_one hs le_rfl hc] at h

omit [Algebra ℚ k] [IsScalarTower k A W] [IsScalarTower k A W'] in
/-- A multilinear map of degree zero commutes with the action of all elements of the algebra on the
first letter. -/
theorem IsLin.map_smul_mul (hF' : IsLin 𝓦 0 F) (b : A) (x : W) (c : GSym 𝓦.gr) :
    F (ι 𝓦.gr (b • x) * c) = b • F (ι 𝓦.gr x * c) := by
  induction b using Decomposition.inductionOn 𝓐.gr with
  | zero => simp
  | homogeneous b => rw [hF' b.2, zero_mul, Int.negOnePow_zero, one_smul]
  | add b b' h h' => rw [add_smul, map_add, add_mul, map_add, h, h', add_smul]

omit [IsScalarTower k A W] in
/-- The defect is multilinear over the graded algebra. -/
theorem isLin_defect (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0) (hF' : IsLin 𝓦 0 F)
    (hQ : ∀ a c, s.Q a c = s'.Q a (expo F c)) : IsLin 𝓦 1 (defect s s' F) := by
  intro i a ha x c
  rw [one_mul]
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add x y hx hy =>
    rw [smul_add, map_add, map_add, add_mul, add_mul, map_add, map_add, hx, hy, smul_add, smul_add]
  | @homogeneous j x =>
    obtain ⟨x, hx⟩ := x
    dsimp only
    -- the two parts of the defect as sums over the coproduct
    let B : W' →ₗ[k] GSym 𝓦.gr →ₗ[k] W' := ((mulι (𝒲 := 𝓦'.gr)).compl₂ (expo F)).compr₂ s'.q
    have hB : ∀ y v, B y v = s'.q (ι 𝓦'.gr y * expo F v) := fun _ _ ↦ rfl
    have h₁ : ∀ y, s'.q (expo F (ι 𝓦.gr y * c)) =
        TensorProduct.lift (B ∘ₗ GSym.curry F y) (comul c) := fun y ↦ by
      have h : s'.q ∘ₗ TensorProduct.lift ((mulι (𝒲 := 𝓦'.gr)).compl₂ (expo F) ∘ₗ GSym.curry F y) =
          TensorProduct.lift (B ∘ₗ GSym.curry F y) := TensorProduct.ext' fun u v ↦ rfl
      rw [expo_ι_mul hF hF1, ← h]
      rfl
    have h₂ : ∀ g : GSym 𝓦.gr →ₗ[k] W, F (coder g c) =
        TensorProduct.lift (GSym.curry F ∘ₗ g) (comul c) := fun g ↦ by
      have h : F ∘ₗ TensorProduct.lift (mulι (𝒲 := 𝓦.gr) ∘ₗ g) =
          TensorProduct.lift (GSym.curry F ∘ₗ g) := TensorProduct.ext' fun u v ↦ rfl
      rw [← h]
      rfl
    -- the terms which contain the anchors
    let Ψ : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] W' :=
      B ∘ₗ GSym.curry F (a • x) - i.negOnePow • a • (B ∘ₗ GSym.curry F x)
    let Ψ' : GSym 𝓦.gr →ₗ[k] GSym 𝓦.gr →ₗ[k] W' := LinearMap.mk₂ k
      (fun u v ↦ s.Q a (sg (GSym.gr 𝓦.gr) j u) • F (ι 𝓦.gr x * v))
      (fun _ _ _ ↦ by simp only [map_add, add_smul])
      (fun r _ _ ↦ by simp only [map_smul, smul_assoc])
      (fun _ _ _ ↦ by simp only [mul_add, map_add, smul_add])
      (fun r _ _ ↦ by rw [mul_smul_comm, map_smul, smul_comm])
    have hΨ' : ∀ u v, Ψ' u v = s.Q a (sg (GSym.gr 𝓦.gr) j u) • F (ι 𝓦.gr x * v) := fun _ _ ↦ rfl
    have h₃ : TensorProduct.lift (B ∘ₗ GSym.curry F (a • x)) =
        i.negOnePow • a • TensorProduct.lift (B ∘ₗ GSym.curry F x) + TensorProduct.lift Ψ :=
      TensorProduct.ext' fun u v ↦ by
        simp only [Ψ, TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.smul_apply]
        abel
    have h₄ : TensorProduct.lift (GSym.curry F ∘ₗ GSym.curry s.q (a • x)) =
        i.negOnePow • a • TensorProduct.lift (GSym.curry F ∘ₗ GSym.curry s.q x) +
          TensorProduct.lift Ψ' :=
      TensorProduct.ext' fun u v ↦ by
        simp only [hΨ', TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.smul_apply, GSym.curry_apply]
        rw [s.leibniz ha hx, map_add, add_mul, map_add, map_units_smul, smul_mul_assoc,
          map_units_smul, hF'.map_smul_mul, hF'.map_smul_mul]
    have h₅ : TensorProduct.lift Ψ' (comul c) = TensorProduct.lift Ψ (comul c) := by
      refine comul_comm c Ψ Ψ' fun l m u hu' v hv ↦ ?_
      have hy := hF _ _ (ι_mul_mem_gr hx hv)
      rw [add_zero] at hy
      have hE := isHomog_expo hF hF1 _ _ hu'
      rw [add_zero] at hE
      have e : Ψ v u = s'.Q a (sg (GSym.gr 𝓦'.gr) (j + m) (expo F u)) • F (ι 𝓦.gr x * v) := by
        simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hB,
          GSym.curry_apply]
        rw [hF'.map_smul_mul, s'.leibniz ha hy]
        abel
      rw [e, hΨ', sg_apply hu', sg_apply hE, map_units_smul, map_units_smul, ← hQ,
        smul_assoc, smul_assoc, negOnePow_smul_smul]
      congr 1
      sign
    have h₆ : F (coder s.q (ι 𝓦.gr (a • x) * c)) =
        i.negOnePow • a • F (coder s.q (ι 𝓦.gr x * c)) + TensorProduct.lift Ψ' (comul c) := by
      rw [coder_ι_mul s.isHomog_q (𝓦.smul_mem ha hx), coder_ι_mul s.isHomog_q hx, map_add, map_add,
        map_units_smul, map_units_smul, hF'.map_smul_mul, h₂, h₂, h₄, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply, smul_add, smul_add, smul_comm a,
        negOnePow_smul_smul, one_mul, one_mul]
      abel
    simp only [defect, LinearMap.sub_apply, LinearMap.comp_apply]
    rw [h₆, h₁, h₁, h₃, h₅, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      smul_sub, smul_sub]
    abel

omit [IsScalarTower k A W] [IsScalarTower k A W'] in
/-- The change of the defect in the lowest arity in which the Taylor coefficients are changed. -/
theorem defect_add (hF : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F) (hF1 : F 1 = 0) {δ : W →ₗ[k] W}
    {δ' : W' →ₗ[k] W'} (hs : ∀ x, s.q (ι 𝓦.gr x) = δ x) (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = δ' x)
    {t : GSym 𝓦.gr →ₗ[k] W'} (ht : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 t) {n : ℕ} (hn : VanishLE n t)
    {r : ℕ} (hr : r ≤ n + 1) {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr r) :
    defect s s' (F + t) c = defect s s' F c + δ' (t c) - t (der δ c) := by
  simp only [defect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply]
  rw [expo_add_apply hF hF1 ht hn hr hc, map_add, hs', hn.comp_coder s.q_one hs hr hc]
  abel

end Defect

section Lift

variable {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : GrModule 𝓐 M}

/-- A linear map `F` which lifts `P` through `p` and which satisfies the equation of an
`L∞`-morphism on words with at most `n` letters. -/
structure LInfHom.IsPartialLift (s : LInfAlgebroid 𝓦.toGrModule) (s' : LInfAlgebroid 𝓦'.toGrModule)
    (p : W' →ₗ[A] M) (P : GSym 𝓦.gr →ₗ[k] M) (n : ℕ) (F : GSym 𝓦.gr →ₗ[k] W') : Prop where
  isHomog : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 F
  map_one : F 1 = 0
  isLin : IsLin 𝓦.toGrModule 0 F
  lift : ∀ c, p (F c) = P c
  vanish : VanishLE n (defect s s' F)

namespace LInfHom.IsPartialLift

variable {s : LInfAlgebroid 𝓦.toGrModule} {s' : LInfAlgebroid 𝓦'.toGrModule} {ℓ : LInfAlgebroid 𝓜}
  {p : W' →ₗ[A] M} {P : LInfHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid} {n : ℕ}
  {F : GSym 𝓦.gr →ₗ[k] W'}

omit [IsScalarTower k A W] in
theorem map_expo (hF : IsPartialLift s s' p P.F n F)
    (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p) (c : GSym 𝓦.gr) :
    GSym.map (p.restrictScalars k) hp.map_mem (expo F c) = expo (ℳ := 𝓜.gr) P.F c := by
  have h : p.restrictScalars k ∘ₗ F = P.F := LinearMap.ext hF.lift
  rw [GSym.map_expo hF.isHomog hF.map_one, h]

omit [IsScalarTower k A W] in
theorem map_Q (hF : IsPartialLift s s' p P.F n F)
    (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p) (a : A) (c : GSym 𝓦.gr) :
    s.Q a c = s'.Q a (expo F c) := by
  rw [hp.map_Q, hF.map_expo hp, P.map_Q]

omit [IsScalarTower k A W] in
theorem map_defect (hF : IsPartialLift s s' p P.F n F)
    (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p) (c : GSym 𝓦.gr) :
    p (defect s s' F c) = 0 := by
  rw [defect, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, LinearMap.comp_apply, hp.map_q,
    hF.map_expo hp, P.map_q, hF.lift, sub_self]

/-- One step of the construction: the defect in the lowest arity is closed and has values in the
acyclic kernel, and therefore it can be removed. -/
theorem exists_step (hF : IsPartialLift s s' p P.F n F) (h𝓐 : 𝓐.IsNonneg)
    (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove) (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p) {𝓝 : FilModule 𝓐 W'}
    (h𝓝 : IsAcyclicKernel 𝓦' p 𝓝) :
    ∃ F', IsPartialLift s s' p P.F (n + 1) F' ∧ VanishLE n (F' - F) := by
  have memgr : ∀ (m : ℤ) (f : GSym 𝓦.gr →ₗ[k] W'), f ∈ (funModule 𝓦 𝓝 (n + 1)).gr m ↔
      IsHomog (GSym.gr 𝓦.gr) 𝓝.gr m f ∧ IsLin 𝓦.toGrModule m f ∧
        ∀ s, s ≠ n + 1 → ∀ c ∈ ar 𝓦.gr s, f c = 0 := fun _ _ ↦ Iff.rfl
  have hD : IsHomog (GSym.gr 𝓦.gr) 𝓝.gr 1 (defect s s' F) := fun i c hc ↦
    h𝓝.mem_gr.2 ⟨isHomog_defect s s' hF.isHomog hF.map_one i c hc, hF.map_defect hp c⟩
  have hD' := isLin_defect s s' hF.isHomog hF.map_one hF.isLin (hF.map_Q hp)
  -- the part of arity `n + 1` of the defect
  let f : GSym 𝓦.gr →ₗ[k] W' := glue fun r ↦ if r = n + 1 then defect s s' F else 0
  have hf₁ : ∀ c ∈ ar 𝓦.gr (n + 1), f c = defect s s' F c := fun c hc ↦ by
    rw [glue_apply _ hc, ite_eq_left rfl]
  have hf₂ : ∀ r, r ≠ n + 1 → ∀ c ∈ ar 𝓦.gr r, f c = 0 := fun r hr c hc ↦ by
    rw [glue_apply _ hc, ite_eq_right hr, LinearMap.zero_apply]
  have hf : f ∈ (funModule 𝓦 𝓝 (n + 1)).gr 1 := by
    refine (memgr _ _).2 ⟨isHomog_glue fun r ↦ ?_, IsLin.glue fun r ↦ ?_, hf₂⟩
    · split_ifs
      · exact hD
      · exact isHomog_zero _
    · split_ifs
      · exact hD'
      · exact IsLin.zero
  have hdf : (funModule 𝓦 𝓝 (n + 1)).d f = 0 := by
    refine hom_ext_ar fun r c hc ↦ ?_
    rw [funModule_d_apply 𝓦 𝓝 hf, Int.negOnePow_one, Units.neg_smul, one_smul, sub_neg_eq_add,
      h𝓝.d_eq, LinearMap.zero_apply]
    by_cases hr : r = n + 1
    · subst hr
      rw [hf₁ c hc, hf₁ _ (der_mem_ar _ hc)]
      exact defect_closed s s' hF.isHomog hF.map_one hs hs' hF.vanish hc
    · rw [hf₂ r hr c hc, hf₂ r hr _ (der_mem_ar _ hc), map_zero, add_zero]
  obtain ⟨K, hK⟩ := h𝓝.finite
  have hK' : (funModule 𝓦 𝓝 (n + 1)).fil K = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg ↦ LinearMap.ext fun c ↦ ?_
    have hgc : g c ∈ 𝓝.fil K := hg c
    rw [hK] at hgc
    exact (Submodule.mem_bot k).1 hgc
  obtain ⟨y, hy, hdy⟩ :=
    (acyclic_funModule h𝓐 𝓑 h𝓑 h𝓝.acyclic (n + 1)).exists_d_eq hK' hf hdf
  rw [sub_self] at hy
  obtain ⟨hy₁, hy₂, hy₃⟩ := (memgr _ _).1 hy
  have hdy' : ∀ c, 𝓦'.d (y c) - y (der 𝓦.d c) = f c := fun c ↦ by
    rw [← hdy, funModule_d_apply 𝓦 𝓝 hy, Int.negOnePow_zero, one_smul, h𝓝.d_eq]
  have ht : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 (-y) :=
    .neg fun i c hc ↦ (h𝓝.mem_gr.1 (hy₁ i c hc)).1
  have hpy : p.restrictScalars k ∘ₗ y = 0 :=
    hom_ext_of_mem (𝒲 := GSym.gr 𝓦.gr) fun i c hc ↦ (h𝓝.mem_gr.1 (hy₁ i c hc)).2
  have hv : VanishLE n (-y) := fun r hr c hc ↦ by
    rw [LinearMap.neg_apply, hy₃ r (by omega) c hc, neg_zero]
  refine ⟨F + -y, ⟨?_, ?_, hF.isLin.add hy₂.neg, fun c ↦ ?_, fun r hr c hc ↦ ?_⟩, ?_⟩
  · exact hF.isHomog.add ht
  · rw [LinearMap.add_apply, hF.map_one, hv 0 (Nat.zero_le _) 1 (one_mem_wt _), add_zero]
  · have := LinearMap.congr_fun hpy c
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.zero_apply] at this
    rw [LinearMap.add_apply, LinearMap.neg_apply, map_add, map_neg, this, hF.lift, neg_zero,
      add_zero]
  · rw [defect_add s s' hF.isHomog hF.map_one hs hs' ht hv hr hc]
    have e : defect s s' F c = f c := by
      rcases Nat.lt_or_eq_of_le hr with hr' | rfl
      · rw [hF.vanish r (by omega) c hc, hf₂ r (by omega) c hc]
      · rw [hf₁ c hc]
    rw [e, ← hdy' c, LinearMap.neg_apply, LinearMap.neg_apply, map_neg]
    abel
  · rwa [add_sub_cancel_left]

end LInfHom.IsPartialLift

/-- The first step of the construction: a multilinear lift of the Taylor coefficients. -/
theorem LInfHom.exists_isPartialLift_zero (𝓑 : DualBasis 𝓦.toGrModule)
    {s : LInfAlgebroid 𝓦.toGrModule} {s' : LInfAlgebroid 𝓦'.toGrModule} {ℓ : LInfAlgebroid 𝓜}
    {p : W' →ₗ[A] M} (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : Function.Surjective p) (P : LInfHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) :
    ∃ F, IsPartialLift s s' p P.F 0 F := by
  obtain ⟨g, hg₁, hg₂, hg₃⟩ := exists_isLin_lift 𝓑 (𝒩 := 𝓦'.gr) (𝒩' := 𝓜.gr) 𝓦'.smul_mem p
    (exists_mem_gr_of_surjective hp.map_mem hp') P.isHomog_F P.isLin_F
  have h1 : glue (fun n ↦ if n = 0 then 0 else g) (1 : GSym 𝓦.gr) = 0 := by
    rw [glue_apply _ (one_mem_wt _), ite_eq_left rfl, LinearMap.zero_apply]
  refine ⟨glue fun n ↦ if n = 0 then 0 else g, isHomog_glue fun n ↦ ?_, h1, IsLin.glue fun n ↦ ?_,
    fun c ↦ ?_, fun r hr c hc ↦ ?_⟩
  · split_ifs
    · exact isHomog_zero _
    · exact hg₁
  · split_ifs
    · exact IsLin.zero
    · exact hg₂
  · refine LinearMap.congr_fun (f := p.restrictScalars k ∘ₗ glue fun n ↦ if n = 0 then 0 else g)
      (g := P.F) (hom_ext_ar fun n c hc ↦ ?_) c
    rw [LinearMap.comp_apply, glue_apply _ hc]
    split_ifs with hn
    · subst hn
      rw [eq_counit_smul_one hc, map_smul P.F, P.F_one, smul_zero, LinearMap.zero_apply, map_zero]
    · exact hg₃ c
  · obtain rfl : r = 0 := by omega
    rw [eq_counit_smul_one hc, map_smul, defect, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, expo_one h1, s'.q_one, coder_one, s.q_one, map_zero, map_zero, sub_self,
      smul_zero]

end Lift

/-- **Lifting of `L∞`-morphisms.** Let `𝓐` have no nonzero elements of negative degree. Let
`p : 𝓦' → 𝓜` be a strict surjective morphism of `L∞`-algebroids whose kernel is acyclic for a finite
filtration, and let `𝓦` be graded projective with generators in degrees which are bounded above.
Then every `L∞`-morphism `P : 𝓦 → 𝓜` lifts to an `L∞`-morphism `𝓦 → 𝓦'`. -/
theorem LInfHom.exists_lift (h𝓐 : 𝓐.IsNonneg) {𝓦 : DGModule 𝓐 W}
    (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove) {s : LInfAlgebroid 𝓦.toGrModule}
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) {𝓦' : DGModule 𝓐 W'} {s' : LInfAlgebroid 𝓦'.toGrModule}
    (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x) {𝓜 : GrModule 𝓐 M} {ℓ : LInfAlgebroid 𝓜}
    {p : W' →ₗ[A] M} (hp : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p)
    (hp' : Function.Surjective p) {𝓝 : FilModule 𝓐 W'} (h𝓝 : IsAcyclicKernel 𝓦' p 𝓝)
    (P : LInfHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) :
    ∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid, ∀ c, p (F.F c) = P.F c := by
  obtain ⟨F₀, hF₀⟩ := exists_isPartialLift_zero 𝓑 hp hp' P
  have step : ∀ (n : ℕ) (F : GSym 𝓦.gr →ₗ[k] W'), IsPartialLift s s' p P.F n F →
      ∃ F', IsPartialLift s s' p P.F (n + 1) F' ∧ VanishLE n (F' - F) := fun n F hF ↦
    hF.exists_step h𝓐 𝓑 h𝓑 hs hs' hp h𝓝
  choose! g hg hg' using step
  let f : ℕ → GSym 𝓦.gr →ₗ[k] W' := fun n ↦ Nat.rec F₀ (fun n F ↦ g n F) n
  have hf : ∀ n, IsPartialLift s s' p P.F n (f n) := fun n ↦ by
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
  have hh : IsHomog (GSym.gr 𝓦.gr) 𝓦'.gr 0 (glue f) := isHomog_glue fun n ↦ (hf n).isHomog
  have h1 : glue f (1 : GSym 𝓦.gr) = 0 := by rw [glue_apply _ (one_mem_wt _), (hf 0).map_one]
  have hD : defect s s' (glue f) = 0 := hom_ext_ar fun n c hc ↦ by
    have hv : VanishLE n (glue f - f n) := fun r hr c hc ↦ by
      rw [LinearMap.sub_apply, glue_apply _ hc, hf' r n hr c hc, sub_self]
    have h := defect_add s s' (hf n).isHomog (hf n).map_one hs hs' (hh.sub (hf n).isHomog) hv
      (Nat.le_succ n) hc
    rw [add_sub_cancel, (hf n).vanish n le_rfl c hc, hv n le_rfl c hc,
      hv n le_rfl _ (der_mem_ar _ hc), map_zero, add_zero, sub_zero] at h
    rw [h, LinearMap.zero_apply]
  have hF : IsPartialLift s s' p P.F 0 (glue f) := by
    refine ⟨hh, h1, IsLin.glue fun n ↦ (hf n).isLin, fun c ↦ ?_, fun r _ c _ ↦ ?_⟩
    · refine LinearMap.congr_fun (f := p.restrictScalars k ∘ₗ glue f) (g := P.F)
        (hom_ext_ar fun n c hc ↦ ?_) c
      rw [LinearMap.comp_apply, glue_apply _ hc]
      exact (hf n).lift c
    · rw [hD, LinearMap.zero_apply]
  refine ⟨⟨glue f, h1, hh, hF.isLin, fun c ↦ ?_, hF.map_Q hp⟩, hF.lift⟩
  have := LinearMap.congr_fun hD c
  rwa [defect, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, sub_eq_zero] at this

end HolFol
