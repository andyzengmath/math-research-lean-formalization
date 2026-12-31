module

public import HolFol.Algebroid
public import HolFol.Der

/-!
# Symmetrization of multilinear maps

The map `GSym.curry` splits off the first letter of a word. Conversely, `GSym.symm` sums over all
ways to split off one letter. On words with `n` letters, `GSym.symm (GSym.curry f)` is `n • f`
(`GSym.symm_curry`), and both operations preserve multilinearity over the graded algebra. This
replaces the symmetrizing idempotent; the division by `n` needs characteristic zero.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]
variable {X : Type*} [AddCommGroup X] [Module k X]
variable {𝓦 : GrModule 𝓐 W} {𝒩 : ℤ → Submodule k N}

namespace IsLin

variable {m : ℤ} {f g : GSym 𝓦.gr →ₗ[k] N}

omit [IsScalarTower k A W] in
/-- The left multiplication by a homogeneous element of the algebra changes the degree of a
multilinear map. -/
theorem algebra_smul (hf : IsLin 𝓦 m f) {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) :
    IsLin 𝓦 (i + m) (a • f) := fun j b hb x c ↦ by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hf hb, smul_comm a, smul_smul a b,
    𝓐.comm ha hb, smul_assoc, mul_smul, negOnePow_smul_smul]
  congr 1; sign

omit [IsScalarTower k A W] [IsScalarTower k A N] in
theorem add (hf : IsLin 𝓦 m f) (hg : IsLin 𝓦 m g) : IsLin 𝓦 m (f + g) := by
  intro i a ha x c
  rw [LinearMap.add_apply, LinearMap.add_apply, hf ha, hg ha, smul_add, smul_add]

omit [IsScalarTower k A W] [IsScalarTower k A N] in
theorem neg (hf : IsLin 𝓦 m f) : IsLin 𝓦 m (-f) := by
  intro i a ha x c
  rw [LinearMap.neg_apply, LinearMap.neg_apply, hf ha, smul_neg, smul_neg]

omit [IsScalarTower k A W] in
theorem smul (hf : IsLin 𝓦 m f) (r : k) : IsLin 𝓦 m (r • f) := by
  intro i a ha x c
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hf ha, smul_comm r, smul_comm r]

omit [IsScalarTower k A W] [IsScalarTower k A N] in
theorem zero : IsLin 𝓦 m (0 : GSym 𝓦.gr →ₗ[k] N) := by
  intro i a _ x c
  rw [LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, smul_zero]

omit [IsScalarTower k A W] [IsScalarTower k A N] in
/-- A map which is multilinear in the first letter is multilinear in the second letter. -/
theorem curry (hf : IsLin 𝓦 m f) {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i) :
    IsLin 𝓦 (m + i) (GSym.curry f x) := by
  intro j a ha y c
  rw [GSym.curry_apply, GSym.curry_apply]
  induction y using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add y y' hy hy' => simp only [smul_add, map_add, add_mul, mul_add, hy, hy']
  | @homogeneous l y =>
    rw [← mul_assoc, ι_mul_ι hx (𝓦.smul_mem ha y.2), smul_mul_assoc, map_units_smul, mul_assoc,
      hf ha, ← mul_assoc (ι 𝓦.gr x), ι_mul_ι hx y.2, smul_mul_assoc, map_units_smul, mul_assoc,
      smul_comm a, negOnePow_smul_smul, negOnePow_smul_smul]
    congr 1; sign

omit [IsScalarTower k A W] in
/-- A map which is multilinear on words with `n` letters, for every `n`, is multilinear. -/
theorem glue {f : ℕ → GSym 𝓦.gr →ₗ[k] N} (hf : ∀ n, IsLin 𝓦 m (f n)) :
    IsLin 𝓦 m (GSym.glue f) := by
  intro i a ha x c
  have h : GSym.glue f ∘ₗ mulι (a • x) =
      (m * i).negOnePow • (Algebra.lsmul k k N a ∘ₗ GSym.glue f ∘ₗ mulι x) :=
    hom_ext_ar fun n c hc ↦ by
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, mulι_apply, Algebra.lsmul_coe]
      rw [glue_apply f (ι_mul_mem_ar_succ _ hc), glue_apply f (ι_mul_mem_ar_succ _ hc), hf _ ha]
  exact LinearMap.congr_fun h c

end IsLin

omit [IsScalarTower k A W] in
theorem isHomog_glue {𝒳 : ℤ → Submodule k X} {m : ℤ} {f : ℕ → GSym 𝓦.gr →ₗ[k] X}
    (hf : ∀ n, IsHomog (GSym.gr 𝓦.gr) 𝒳 m (f n)) :
    IsHomog (GSym.gr 𝓦.gr) 𝒳 m (GSym.glue f) := by
  intro i c hc
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    rw [glue_apply f (hl.mem_wt _)]
    exact hf _ _ _ (hl.mem_wt _)

namespace GSym

/-- The symmetrization of a map `G : W → Hom (GSym, X)`: the sum of `± G x c'` over all ways to
split off one letter `x` from a word. -/
noncomputable def symm (G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X) : GSym 𝓦.gr →ₗ[k] X :=
  TensorProduct.lift G ∘ₗ pol

omit [IsScalarTower k A W] in
@[simp]
theorem symm_one (G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X) : symm G 1 = 0 := by
  rw [symm, LinearMap.comp_apply, pol_one, map_zero]

omit [IsScalarTower k A W] in
theorem symm_ι_mul (G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X) {i : ℤ} {x : W} (hx : x ∈ 𝓦.gr i)
    (c : GSym 𝓦.gr) :
    symm G (ι 𝓦.gr x * c) = G x c + symm ((G.compl₂ (mulι x)) ∘ₗ sg 𝓦.gr i) c := by
  have h : TensorProduct.lift G ∘ₗ signMul 𝓦.gr x =
      TensorProduct.lift ((G.compl₂ (mulι x)) ∘ₗ sg 𝓦.gr i) :=
    TensorProduct.ext' fun y c ↦ by
      rw [LinearMap.comp_apply, signMul_tmul hx]
      rfl
  have h' := LinearMap.congr_fun h (pol c)
  rw [LinearMap.comp_apply] at h'
  rw [symm, LinearMap.comp_apply, pol_ι_mul, map_add, h']
  rfl

omit [IsScalarTower k A W] in
/-- The symmetrization as a sum over the terms of the coproduct. -/
theorem symm_eq_lift_comul (G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X) (c : GSym 𝓦.gr) :
    symm G c = TensorProduct.lift (G ∘ₗ letter 𝓦.gr) (comul c) := by
  have h : TensorProduct.lift G ∘ₗ LinearMap.rTensor (GSym 𝓦.gr) (letter 𝓦.gr) =
      TensorProduct.lift (G ∘ₗ letter 𝓦.gr) := TensorProduct.ext' fun a b ↦ rfl
  exact LinearMap.congr_fun h (comul c)

omit [IsScalarTower k A W] in
/-- If `G x` vanishes on words with one letter less than `c` has, then the symmetrization vanishes
on `c`. -/
theorem symm_eq_zero_of_ar {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X} {s : ℕ}
    (hG : ∀ x, ∀ t, t + 1 = s → ∀ c ∈ ar 𝓦.gr t, G x c = 0) {c : GSym 𝓦.gr}
    (hc : c ∈ ar 𝓦.gr s) : symm G c = 0 := by
  rw [symm_eq_lift_comul]
  refine (Submodule.mem_bot k).1 (lift_comul_mem hc _ _ fun i j hij a ha b hb ↦ ?_)
  rw [Submodule.mem_bot, LinearMap.comp_apply]
  by_cases hi : i = 1
  · exact hG _ j (by omega) b hb
  · rw [letter_eq_zero hi ha, map_zero, LinearMap.zero_apply]

omit [IsScalarTower k A W] in
theorem symm_sub (G G' : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X) : symm (G - G') = symm G - symm G' := by
  rw [symm, symm, symm, ← LinearMap.sub_comp]
  congr 1
  exact TensorProduct.ext' fun a b ↦ by simp

omit [IsScalarTower k A W] in
/-- Splitting off a letter and putting it back multiplies a word with `n` letters by `n`. -/
theorem symm_curry (f : GSym 𝓦.gr →ₗ[k] X) {n : ℕ} {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr n) :
    symm (curry f) c = n • f c := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, smul_add]
  | smul r a _ ha => rw [map_smul, map_smul, ha, smul_comm]
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    induction hl generalizing f with
    | one => simp
    | @cons i x hx l c hc ih =>
      have h : ((curry f).compl₂ (mulι x)) ∘ₗ sg 𝓦.gr i = curry (curry f x) :=
        hom_ext_of_mem (𝒲 := 𝓦.gr) fun j y hy ↦ LinearMap.ext fun c ↦ by
          simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, mulι_apply, sg_apply hy,
            map_units_smul, LinearMap.smul_apply, curry_apply]
          rw [← mul_assoc, ← mul_assoc, ι_mul_ι hx hy, smul_mul_assoc, map_units_smul]
      rw [symm_ι_mul _ hx, h, ih, curry_apply, List.map_cons, List.sum_cons, add_smul,
        one_smul]

omit [IsScalarTower k A W] in
theorem symm_comp {Y : Type*} [AddCommGroup Y] [Module k Y] (g : X →ₗ[k] Y)
    (G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X) (c : GSym 𝓦.gr) :
    symm (G.compr₂ g) c = g (symm G c) := by
  have h : TensorProduct.lift (G.compr₂ g) = g ∘ₗ TensorProduct.lift G :=
    TensorProduct.ext' fun a b ↦ rfl
  rw [symm, h]
  rfl

omit [IsScalarTower k A W] in
/-- If every `G x` is supported on words with `n` letters, then the symmetrization is supported on
words with `n + 1` letters. -/
theorem symm_eq_zero {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X} {n : ℕ}
    (hG : ∀ x, ∀ s, s ≠ n → ∀ c ∈ ar 𝓦.gr s, G x c = 0) {s : ℕ} (hs : s ≠ n + 1) {c : GSym 𝓦.gr}
    (hc : c ∈ ar 𝓦.gr s) : symm G c = 0 := by
  exact symm_eq_zero_of_ar (fun x t ht c hc ↦ hG x t (by omega) c hc) hc

omit [IsScalarTower k A W] in
theorem symm_mem {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X} {S : Submodule k X} (hG : ∀ x c, G x c ∈ S)
    (c : GSym 𝓦.gr) : symm G c ∈ S := by
  rw [symm, LinearMap.comp_apply]
  induction pol c using TensorProduct.inductionOn with
  | tmul x c => exact hG x c
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end GSym

omit [IsScalarTower k A W] in
theorem isHomog_symm {𝒳 : ℤ → Submodule k X} {m : ℤ} {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] X}
    (hG : ∀ i, ∀ x ∈ 𝓦.gr i, IsHomog (GSym.gr 𝓦.gr) 𝒳 (m + i) (G x)) :
    IsHomog (GSym.gr 𝓦.gr) 𝒳 m (symm G) := by
  intro i c hc
  rw [symm_eq_lift_comul]
  refine lift_comul_mem_gr hc _ _ fun j l hjl a ha b hb ↦ ?_
  have ha' := isHomog_letter j a ha
  rw [add_zero] at ha'
  have := hG j _ ha' l b hb
  rwa [show l + (m + j) = i + m by rw [← hjl]; ring] at this

omit [IsScalarTower k A W] in
/-- The symmetrization of a map which is multilinear over the graded algebra is multilinear. -/
theorem isLin_symm {m : ℤ} {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] N}
    (hG : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x c, G (a • x) c = (m * i).negOnePow • a • G x c)
    (hG' : ∀ i, ∀ x ∈ 𝓦.gr i, IsLin 𝓦 (m + i) (G x)) : IsLin 𝓦 m (symm G) := by
  intro i a ha y c
  induction y using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | add y y' hy hy' => simp only [smul_add, map_add, add_mul, hy, hy']
  | @homogeneous j y =>
    have h : (G.compl₂ (mulι (a • (y : W)))) ∘ₗ sg 𝓦.gr (i + j) =
        ((G.compl₂ (mulι (y : W))) ∘ₗ sg 𝓦.gr j).compr₂
          ((m * i).negOnePow • Algebra.lsmul k k N a) :=
      hom_ext_of_mem (𝒲 := 𝓦.gr) fun l z hz ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.compr₂_apply, mulι_apply,
          sg_apply hz, map_units_smul, LinearMap.smul_apply, Algebra.lsmul_coe]
        rw [hG' l z hz ha, negOnePow_smul_smul, negOnePow_smul_smul]
        congr 1; sign
    rw [symm_ι_mul _ (𝓦.smul_mem ha y.2), h, symm_comp, symm_ι_mul _ y.2, hG i a ha,
      LinearMap.smul_apply, Algebra.lsmul_coe, smul_add, smul_add]

/-- A graded projective module: `coord` and `e` are a dual basis with homogeneous generators. -/
structure DualBasis (𝓦 : GrModule 𝓐 W) where
  /-- The index set of the generators. -/
  I : Type*
  /-- The generators. -/
  e : I → W
  /-- The degrees of the generators. -/
  deg : I → ℤ
  /-- The coordinates. -/
  coord : W →ₗ[A] I →₀ A
  e_mem : ∀ i, e i ∈ 𝓦.gr (deg i)
  coord_mem : ∀ {j x}, x ∈ 𝓦.gr j → ∀ i, coord x i ∈ 𝓐.gr (j - deg i)
  sum_coord : ∀ x, Finsupp.linearCombination A e (coord x) = x

namespace DualBasis

/-- The degrees of the generators are bounded above. -/
def BoundedAbove (𝓑 : DualBasis 𝓦) : Prop := ∃ b : ℤ, ∀ i, 𝓑.deg i ≤ b

/-- The linear map of degree `m` over the graded algebra which is determined by values `y i` for the
generators: `x ↦ ∑ i, (-1) ^ (m |xᵢ|) xᵢ y i`, where `xᵢ` are the coordinates of `x`. -/
noncomputable def extend (𝓑 : DualBasis 𝓦) (m : ℤ) (y : 𝓑.I → N) : W →ₗ[k] N :=
  (Finsupp.lsum k fun i ↦ ((LinearMap.toSpanSingleton A N (y i)).restrictScalars k) ∘ₗ
    sg 𝓐.gr m) ∘ₗ 𝓑.coord.restrictScalars k

omit [IsScalarTower k A W] in
theorem sg_mul_of_mem {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (m : ℤ) (b : A) :
    sg 𝓐.gr m (a * b) = (m * i).negOnePow • (a * sg 𝓐.gr m b) := by
  rw [𝓐.sg_mul, sg_apply ha, smul_mul_assoc]

theorem extend_apply (𝓑 : DualBasis 𝓦) (m : ℤ) (y : 𝓑.I → N) (x : W) :
    𝓑.extend m y x = (𝓑.coord x).sum fun i a ↦ sg 𝓐.gr m a • y i := by
  rfl

theorem extend_add (𝓑 : DualBasis 𝓦) (m : ℤ) (y z : 𝓑.I → N) :
    𝓑.extend m (y + z) = 𝓑.extend m y + 𝓑.extend m z :=
  LinearMap.ext fun x ↦ by
    simp only [LinearMap.add_apply, extend_apply, Pi.add_apply, smul_add, Finsupp.sum_add]

theorem extend_smul (𝓑 : DualBasis 𝓦) (m : ℤ) (y : 𝓑.I → N) {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i)
    (x : W) : 𝓑.extend m y (a • x) = (m * i).negOnePow • a • 𝓑.extend m y x := by
  have h : ∀ v : 𝓑.I →₀ A, ((a • v).sum fun i a ↦ sg 𝓐.gr m a • y i) =
      (m * i).negOnePow • a • v.sum fun i a ↦ sg 𝓐.gr m a • y i := fun v ↦ by
    rw [Finsupp.sum_smul_index (fun i ↦ by simp), Finsupp.smul_sum, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun j _ ↦ ?_
    rw [sg_mul_of_mem ha, smul_assoc, mul_smul]
  rw [extend_apply, extend_apply, map_smul, h]

theorem isHomog_extend (𝓑 : DualBasis 𝓦) {m : ℤ} {y : 𝓑.I → N}
    (h𝒩 : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝒩 j → a • x ∈ 𝒩 (i + j))
    (hy : ∀ i, y i ∈ 𝒩 (𝓑.deg i + m)) : IsHomog 𝓦.gr 𝒩 m (𝓑.extend m y) := by
  intro j x hx
  rw [extend_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have := h𝒩 (sg_mem (𝓑.coord_mem hx i) m) (hy i)
  rwa [show j - 𝓑.deg i + (𝓑.deg i + m) = j + m by ring] at this

/-- The extension from the generators commutes with linear maps over the graded algebra. -/
theorem map_extend (𝓑 : DualBasis 𝓦) {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N']
    [IsScalarTower k A N'] (φ : N →ₗ[A] N') (m : ℤ) (y : 𝓑.I → N) (x : W) :
    φ (𝓑.extend m y x) = 𝓑.extend m (fun i ↦ φ (y i)) x := by
  rw [extend_apply, extend_apply, map_finsuppSum]
  exact Finsupp.sum_congr fun i _ ↦ map_smul φ _ _

/-- Every linear map over the graded algebra is determined by its values on the generators. -/
theorem extend_eq (𝓑 : DualBasis 𝓦) {m : ℤ} {G : W →ₗ[k] N}
    (hG : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, G (a • x) = (m * i).negOnePow • a • G x) :
    𝓑.extend m (fun i ↦ G (𝓑.e i)) = G := by
  ext x
  have h : ∀ (a : A) (y : W), G (a • y) = sg 𝓐.gr m a • G y := fun a y ↦ by
    induction a using Decomposition.inductionOn 𝓐.gr with
    | zero => simp
    | add a b ha hb => rw [add_smul, map_add, map_add, add_smul, ha, hb]
    | homogeneous a => rw [hG _ _ a.2, sg_apply a.2, smul_assoc]
  conv_rhs => rw [← 𝓑.sum_coord x, Finsupp.linearCombination_apply, map_finsuppSum]
  rw [extend_apply]
  exact Finsupp.sum_congr fun i _ ↦ (h _ _).symm

end DualBasis

variable (𝓦 𝒩) in
/-- The homogeneous multilinear maps of degree `m`. -/
def homogLin (m : ℤ) : Submodule k (GSym 𝓦.gr →ₗ[k] N) where
  carrier := {f | IsHomog (GSym.gr 𝓦.gr) 𝒩 m f ∧ IsLin 𝓦 m f}
  add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
  zero_mem' := ⟨isHomog_zero m, IsLin.zero⟩
  smul_mem' r _ h := ⟨h.1.smul r, h.2.smul r⟩

/-- The lifting of a multilinear map on words with `n` letters. -/
theorem exists_isLin_lift_ar [Algebra ℚ k] (𝓑 : DualBasis 𝓦)
    {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
    {𝒩' : ℤ → Submodule k N'}
    (h𝒩 : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝒩 j → a • x ∈ 𝒩 (i + j))
    (p : N →ₗ[A] N') (hp : ∀ j, ∀ y ∈ 𝒩' j, ∃ x ∈ 𝒩 j, p x = y) (n : ℕ) {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] N'} (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩' m f) (hf' : IsLin 𝓦 m f) :
    ∃ g : GSym 𝓦.gr →ₗ[k] N, IsHomog (GSym.gr 𝓦.gr) 𝒩 m g ∧ IsLin 𝓦 m g ∧
      ∀ c ∈ ar 𝓦.gr n, p (g c) = f c := by
  induction n generalizing m f with
  | zero =>
    obtain ⟨y, hy, hy'⟩ := hp _ _ (hf 0 1 (one_mem_wt _))
    refine ⟨(LinearMap.toSpanSingleton k N y) ∘ₗ counit 𝓦.gr, ?_, ?_, ?_⟩
    · intro i c hc
      rw [← zero_add m]
      exact counit_smul_mem hc hy
    · intro i a _ x c
      simp
    · intro c hc
      rw [eq_counit_smul_one hc]
      simp only [map_smul, LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, counit_one,
        one_smul]
      rw [← hy', ← algebraMap_smul A, map_smul, algebraMap_smul]
  | succ n ih =>
    have h := fun i ↦ ih (isHomog_curry hf (𝓑.e_mem i)) (hf'.curry (𝓑.e_mem i))
    choose g hg hg' hgp using h
    set G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] N := 𝓑.extend m g with hGdef
    have hG : IsHomog 𝓦.gr (homogLin 𝓦 𝒩) m G := by
      refine 𝓑.isHomog_extend (fun {i j a φ} ha hφ ↦ ⟨fun l c hc ↦ ?_, hφ.2.algebra_smul ha⟩)
        fun i ↦ ?_
      · have := h𝒩 ha (hφ.1 l c hc)
        rwa [show i + (l + j) = l + (i + j) by ring] at this
      · rw [add_comm]; exact ⟨hg i, hg' i⟩
    have hG₁ : ∀ i, ∀ x ∈ 𝓦.gr i, IsHomog (GSym.gr 𝓦.gr) 𝒩 (m + i) (G x) := fun i x hx ↦ by
      rw [add_comm]; exact (hG i x hx).1
    have hG₂ : ∀ i, ∀ x ∈ 𝓦.gr i, IsLin 𝓦 (m + i) (G x) := fun i x hx ↦ by
      rw [add_comm]; exact (hG i x hx).2
    have hG₃ : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x c, G (a • x) c = (m * i).negOnePow • a • G x c :=
      fun i a ha x c ↦ by rw [hGdef, 𝓑.extend_smul m g ha]; rfl
    have hGp : ∀ x, ∀ c ∈ ar 𝓦.gr n, p (G x c) = f (ι 𝓦.gr x * c) := fun x c hc ↦ by
      have h₁ := 𝓑.map_extend (p ∘ₗ LinearMap.applyₗ' A c) m g x
      have h₂ : (fun i ↦ (p ∘ₗ LinearMap.applyₗ' A c) (g i)) =
          fun i ↦ (curry f).flip c (𝓑.e i) := funext fun i ↦ hgp i c hc
      rw [h₂, 𝓑.extend_eq fun i a ha x ↦ hf' ha x c] at h₁
      exact h₁
    refine ⟨algebraMap ℚ k (1 / (n + 1)) • symm G, (isHomog_symm hG₁).smul _,
      (isLin_symm hG₃ hG₂).smul _, fun c hc ↦ ?_⟩
    have h₁ : symm (G.compr₂ (p.restrictScalars k)) c = symm (curry f) c := by
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← symm_sub]
      refine symm_eq_zero_of_ar (fun x t ht c' hc' ↦ ?_) hc
      obtain rfl : t = n := by omega
      rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_eq_zero]
      exact hGp x c' hc'
    rw [symm_comp, symm_curry f hc] at h₁
    have h₂ : algebraMap ℚ k (1 / (n + 1)) * ((n + 1 : ℕ) : k) = 1 := by
      rw [← map_natCast (algebraMap ℚ k), ← map_mul, ← map_one (algebraMap ℚ k)]
      congr 1
      rw [Nat.cast_add, Nat.cast_one]
      exact one_div_mul_cancel (by exact_mod_cast n.succ_ne_zero)
    change p.restrictScalars k _ = _
    rw [LinearMap.smul_apply, map_smul, h₁, ← Nat.cast_smul_eq_nsmul k, smul_smul, h₂, one_smul]

/-- **Lifting of multilinear maps.** Let `k` contain the rational numbers and let `W` be graded
projective. Then every symmetric multilinear map `W × ⋯ × W → N'` lifts through a surjection
`N → N'`. -/
theorem exists_isLin_lift [Algebra ℚ k] (𝓑 : DualBasis 𝓦)
    {N' : Type*} [AddCommGroup N'] [Module k N'] [Module A N'] [IsScalarTower k A N']
    {𝒩' : ℤ → Submodule k N'}
    (h𝒩 : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝒩 j → a • x ∈ 𝒩 (i + j))
    (p : N →ₗ[A] N') (hp : ∀ j, ∀ y ∈ 𝒩' j, ∃ x ∈ 𝒩 j, p x = y) {m : ℤ}
    {f : GSym 𝓦.gr →ₗ[k] N'} (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩' m f) (hf' : IsLin 𝓦 m f) :
    ∃ g : GSym 𝓦.gr →ₗ[k] N, IsHomog (GSym.gr 𝓦.gr) 𝒩 m g ∧ IsLin 𝓦 m g ∧
      ∀ c, p (g c) = f c := by
  choose g hg hg' hgp using fun n ↦ exists_isLin_lift_ar 𝓑 h𝒩 p hp n hf hf'
  refine ⟨GSym.glue g, isHomog_glue hg, IsLin.glue hg', fun c ↦ ?_⟩
  refine LinearMap.congr_fun (f := p.restrictScalars k ∘ₗ GSym.glue g)
    (hom_ext_ar fun n c hc ↦ ?_) c
  rw [LinearMap.comp_apply, glue_apply g hc]
  exact hgp n c hc

end HolFol
