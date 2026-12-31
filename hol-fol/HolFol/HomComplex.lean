module

public import HolFol.Symm

/-!
# Relative acyclicity of complexes of multilinear maps

A `HolFol.FilModule 𝓐 N` is a dg module `N` over `𝓐` with a decreasing filtration `fil q`, such that
elements of positive degree of `𝓐` raise the filtration. It is `Acyclic` if every graded piece of
the filtration is acyclic. We prove that this property passes to the module of multilinear maps
`𝓦 × ⋯ × 𝓦 → N`, if `𝓐` has no nonzero elements of negative degree and `𝓦` is graded projective with
generators in degrees which are bounded above. This is the main step of Lemma
`lem:relative-acyclicity` of the paper, where the filtration is by form degree. The lemma itself is
`HolFol.AdaptedResolution.relative_acyclicity`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {N : Type*} [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

/-- A filtered dg module over `𝓐`. The parts `gr m` need not span `N`, since this is used for
modules of linear maps. The operator `sgn` is the multiplication by `(-1) ^ m` on `gr m`. -/
structure FilModule (𝓐 : Cdga k A) (N : Type*) [AddCommGroup N] [Module k N] [Module A N] where
  /-- The homogeneous elements of degree `m`. -/
  gr : ℤ → Submodule k N
  /-- The filtration. -/
  fil : ℕ → Submodule k N
  /-- The differential. -/
  d : N →ₗ[k] N
  /-- The sign operator. -/
  sgn : N →ₗ[k] N
  gr_le : ∀ m, gr m ≤ fil 0
  fil_succ_le : ∀ q, fil (q + 1) ≤ fil q
  smul_gr : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ gr j → a • x ∈ gr (i + j)
  smul_fil : ∀ {i q a x}, a ∈ 𝓐.gr i → x ∈ fil q → a • x ∈ fil q
  smul_fil_succ : ∀ {i q a x}, 0 < i → a ∈ 𝓐.gr i → x ∈ fil q → a • x ∈ fil (q + 1)
  d_gr : ∀ {m x}, x ∈ gr m → d x ∈ gr (m + 1)
  d_fil : ∀ {m q x}, x ∈ gr m → x ∈ fil q → d x ∈ fil q
  sgn_apply : ∀ {m x}, x ∈ gr m → sgn x = m.negOnePow • x
  d_smul : ∀ {i m a x}, a ∈ 𝓐.gr i → x ∈ gr m →
    d (a • x) = 𝓐.d a • x + i.negOnePow • a • d x
  d_d : ∀ {m x}, x ∈ gr m → d (d x) = 0

namespace FilModule

/-- The graded pieces of the filtration are acyclic: if `d x` lies one step deeper in the filtration
than `x`, then `x` is a boundary up to an element which lies one step deeper. -/
def Acyclic (𝓝 : FilModule 𝓐 N) : Prop :=
  ∀ ⦃m q x⦄, x ∈ 𝓝.gr m → x ∈ 𝓝.fil q → 𝓝.d x ∈ 𝓝.fil (q + 1) →
    ∃ y ∈ 𝓝.gr (m - 1), y ∈ 𝓝.fil q ∧ x - 𝓝.d y ∈ 𝓝.fil (q + 1)

omit [IsScalarTower k A N] in
/-- If the filtration is finite and its graded pieces are acyclic, then the complex is acyclic. -/
theorem Acyclic.exists_d_eq {𝓝 : FilModule 𝓐 N} (h : 𝓝.Acyclic) {K : ℕ} (hK : 𝓝.fil K = ⊥)
    {m : ℤ} {x : N} (hx : x ∈ 𝓝.gr m) (hdx : 𝓝.d x = 0) : ∃ y ∈ 𝓝.gr (m - 1), 𝓝.d y = x := by
  have key : ∀ q, ∃ y ∈ 𝓝.gr (m - 1), x - 𝓝.d y ∈ 𝓝.fil q := by
    intro q
    induction q with
    | zero => exact ⟨0, zero_mem _, by rw [map_zero, sub_zero]; exact 𝓝.gr_le m hx⟩
    | succ q ih =>
      obtain ⟨y, hy, hq⟩ := ih
      have hdy : 𝓝.d y ∈ 𝓝.gr m := by simpa using 𝓝.d_gr hy
      obtain ⟨z, hz, -, hz'⟩ := h (sub_mem hx hdy) hq (by
        rw [map_sub, hdx, 𝓝.d_d hy, sub_zero]; exact zero_mem _)
      exact ⟨y + z, add_mem hy hz, by rwa [map_add, ← sub_sub]⟩
  obtain ⟨y, hy, hK'⟩ := key K
  rw [hK, Submodule.mem_bot, sub_eq_zero] at hK'
  exact ⟨y, hy, hK'.symm⟩

omit [IsScalarTower k A N] in
/-- The filtration is stable under multiplication with all elements of the algebra. -/
theorem smul_mem_fil (𝓝 : FilModule 𝓐 N) {q : ℕ} (a : A) {x : N} (hx : x ∈ 𝓝.fil q) :
    a • x ∈ 𝓝.fil q := by
  induction a using Decomposition.inductionOn 𝓐.gr with
  | zero => rw [zero_smul]; exact zero_mem _
  | homogeneous a => exact 𝓝.smul_fil a.2 hx
  | add a b ha hb => rw [add_smul]; exact add_mem ha hb

section HomD

/-- The values of a linear map lie in a submodule if this holds for its values on homogeneous
elements. -/
theorem apply_mem_of_homogeneous {X Y : Type*} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (𝒳 : ℤ → Submodule k X) [Decomposition 𝒳] {f : X →ₗ[k] Y} {S : Submodule k Y}
    (h : ∀ i, ∀ x ∈ 𝒳 i, f x ∈ S) (x : X) : f x ∈ S := by
  induction x using Decomposition.inductionOn 𝒳 with
  | zero => rw [map_zero]; exact zero_mem _
  | homogeneous x => exact h _ _ x.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable (𝓝 : FilModule 𝓐 N) {X : Type*} [AddCommGroup X] [Module k X]
  (𝒳 : ℤ → Submodule k X) [Decomposition 𝒳]

/-- The differential of linear maps `X → N`, for an operator `δ` of degree one on a graded module
`X`. For `f` of degree `m` it is `d ∘ f - (-1) ^ m f ∘ δ` (`homD_apply`). -/
noncomputable abbrev homD (δ : X →ₗ[k] X) : (X →ₗ[k] N) →ₗ[k] X →ₗ[k] N :=
  LinearMap.llcomp k X N N 𝓝.d -
    LinearMap.lcomp k N (sg 𝒳 1 ∘ₗ δ) ∘ₗ LinearMap.llcomp k X N N 𝓝.sgn

variable {𝒳} {δ : X →ₗ[k] X} {m : ℤ} {f : X →ₗ[k] N}

omit [IsScalarTower k A N] in
theorem homD_apply (hδ : IsHomog 𝒳 𝒳 1 δ) (hf : IsHomog 𝒳 𝓝.gr m f) (x : X) :
    𝓝.homD 𝒳 δ f x = 𝓝.d (f x) - m.negOnePow • f (δ x) := by
  have h : 𝓝.sgn ∘ₗ f ∘ₗ sg 𝒳 1 ∘ₗ δ = m.negOnePow • (f ∘ₗ δ) :=
    hom_ext_of_mem (𝒲 := 𝒳) fun i x hx ↦ by
      have hx' := hδ i x hx
      simp only [LinearMap.comp_apply, LinearMap.smul_apply]
      rw [sg_apply hx', map_units_smul, map_units_smul, 𝓝.sgn_apply (hf _ _ hx'),
        negOnePow_smul_smul]
      congr 1; sign
  have h' := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h'
  rw [← h']
  rfl

omit [IsScalarTower k A N] in
theorem homSgn_apply (hf : IsHomog 𝒳 𝓝.gr m f) :
    (LinearMap.lcomp k N (sg 𝒳 1) ∘ₗ LinearMap.llcomp k X N N 𝓝.sgn) f = m.negOnePow • f :=
  hom_ext_of_mem (𝒲 := 𝒳) fun i x hx ↦ by
    change 𝓝.sgn (f (sg 𝒳 1 x)) = m.negOnePow • f x
    rw [sg_apply hx, map_units_smul, map_units_smul, 𝓝.sgn_apply (hf _ _ hx), negOnePow_smul_smul]
    congr 1; sign

omit [IsScalarTower k A N] in
theorem isHomog_homD (hδ : IsHomog 𝒳 𝒳 1 δ) (hf : IsHomog 𝒳 𝓝.gr m f) :
    IsHomog 𝒳 𝓝.gr (m + 1) (𝓝.homD 𝒳 δ f) := fun i x hx ↦ by
  rw [𝓝.homD_apply hδ hf]
  refine sub_mem ?_ (units_smul_mem _ _ ?_)
  · rw [← add_assoc]; exact 𝓝.d_gr (hf i x hx)
  · rw [show i + (m + 1) = i + 1 + m by ring]; exact hf _ _ (hδ i x hx)

omit [IsScalarTower k A N] in
theorem homD_mem_fil (hδ : IsHomog 𝒳 𝒳 1 δ) (hf : IsHomog 𝒳 𝓝.gr m f) {q : ℕ}
    (hq : ∀ x, f x ∈ 𝓝.fil q) (x : X) : 𝓝.homD 𝒳 δ f x ∈ 𝓝.fil q := by
  refine apply_mem_of_homogeneous 𝒳 (fun i x hx ↦ ?_) x
  rw [𝓝.homD_apply hδ hf]
  exact sub_mem (𝓝.d_fil (hf i x hx) (hq x)) (units_smul_mem _ _ (hq _))

omit [IsScalarTower k A N] in
theorem homD_homD (hδ : IsHomog 𝒳 𝒳 1 δ) (hδ' : ∀ x, δ (δ x) = 0) (hf : IsHomog 𝒳 𝓝.gr m f) :
    𝓝.homD 𝒳 δ (𝓝.homD 𝒳 δ f) = 0 :=
  hom_ext_of_mem (𝒲 := 𝒳) fun i x hx ↦ by
    rw [𝓝.homD_apply hδ (𝓝.isHomog_homD hδ hf), 𝓝.homD_apply hδ hf, 𝓝.homD_apply hδ hf, hδ',
      map_zero, smul_zero, sub_zero, map_sub, map_units_smul, 𝓝.d_d (hf i x hx), zero_sub,
      Int.negOnePow_succ, Units.neg_smul, sub_neg_eq_add, neg_add_cancel, LinearMap.zero_apply]

omit [Decomposition 𝒳] in
theorem isHomog_smul {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (hf : IsHomog 𝒳 𝓝.gr m f) :
    IsHomog 𝒳 𝓝.gr (i + m) (a • f) := fun j x hx ↦ by
  rw [show j + (i + m) = i + (j + m) by ring]
  exact 𝓝.smul_gr ha (hf j x hx)

theorem homD_smul (hδ : IsHomog 𝒳 𝒳 1 δ) (hf : IsHomog 𝒳 𝓝.gr m f) {i : ℤ} {a : A}
    (ha : a ∈ 𝓐.gr i) :
    𝓝.homD 𝒳 δ (a • f) = 𝓐.d a • f + i.negOnePow • a • 𝓝.homD 𝒳 δ f :=
  hom_ext_of_mem (𝒲 := 𝒳) fun j x hx ↦ by
    simp only [LinearMap.add_apply, LinearMap.smul_apply]
    rw [𝓝.homD_apply hδ (𝓝.isHomog_smul ha hf), 𝓝.homD_apply hδ hf, LinearMap.smul_apply,
      LinearMap.smul_apply, 𝓝.d_smul ha (hf j x hx), smul_sub, smul_sub, smul_comm a m.negOnePow,
      negOnePow_smul_smul, add_sub_assoc]

end HomD

end FilModule

section Hom

variable (𝓦 : DGModule 𝓐 W) (𝓝 : FilModule 𝓐 N)

omit [IsScalarTower k A W] [IsScalarTower k A N] in
/-- The differential of a linear map of degree `m` over the graded algebra is a linear map of degree
`m + 1` over the graded algebra. -/
theorem homD_isLin {m : ℤ} {G : W →ₗ[k] N} (hG : IsHomog 𝓦.gr 𝓝.gr m G)
    (hG' : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, G (a • x) = (m * i).negOnePow • a • G x) (i : ℤ) (a : A)
    (ha : a ∈ 𝓐.gr i) (x : W) :
    𝓝.homD 𝓦.gr 𝓦.d G (a • x) = ((m + 1) * i).negOnePow • a • 𝓝.homD 𝓦.gr 𝓦.d G x := by
  have hd : IsHomog 𝓦.gr 𝓦.gr 1 𝓦.d := fun _ _ hx ↦ 𝓦.d_mem hx
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp only [smul_zero, map_zero]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add, smul_add]
  | @homogeneous j x =>
    obtain ⟨x, hx⟩ := x
    rw [𝓝.homD_apply hd hG, 𝓝.homD_apply hd hG, hG' i a ha, map_units_smul,
      𝓝.d_smul ha (hG j x hx), 𝓦.d_smul ha, map_add, map_units_smul, hG' _ _ (𝓐.d_mem ha),
      hG' i a ha]
    simp only [smul_add, smul_sub, negOnePow_smul_smul, smul_comm a (Int.negOnePow _)]
    rw [negOnePow_congr (a := m + m * (i + 1)) (b := m * i) (by
        simp only [Int.even_add, Int.even_sub, Int.even_mul, Int.not_even_one]; tauto),
      show m * i + i = (m + 1) * i by ring, show m + (i + m * i) = (m + 1) * i + m by ring]
    abel

/-- The filtered dg module of linear maps `W → N` over the graded algebra. The elements of degree
`m` satisfy `G (a x) = (-1) ^ (m |a|) a G x`, and `d G = d ∘ G - (-1) ^ m G ∘ d`. -/
noncomputable def homModule : FilModule 𝓐 (W →ₗ[k] N) where
  gr m :=
    { carrier := {G | (∀ i, ∀ x ∈ 𝓦.gr i, G x ∈ 𝓝.gr (i + m)) ∧
        ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, G (a • x) = (m * i).negOnePow • a • G x}
      add_mem' := fun {G G'} h h' ↦ ⟨fun i x hx ↦ add_mem (h.1 i x hx) (h'.1 i x hx),
        fun i a ha x ↦ by
          rw [LinearMap.add_apply, LinearMap.add_apply, h.2 i a ha, h'.2 i a ha, smul_add,
            smul_add]⟩
      zero_mem' := ⟨fun i x _ ↦ zero_mem _, fun i a _ x ↦ by simp⟩
      smul_mem' := fun r G h ↦ ⟨fun i x hx ↦ Submodule.smul_mem _ r (h.1 i x hx),
        fun i a ha x ↦ by
          rw [LinearMap.smul_apply, LinearMap.smul_apply, h.2 i a ha, smul_comm r, smul_comm r a]⟩ }
  fil q :=
    { carrier := {G | ∀ x, G x ∈ 𝓝.fil q}
      add_mem' := fun h h' x ↦ add_mem (h x) (h' x)
      zero_mem' := fun _ ↦ zero_mem _
      smul_mem' := fun r _ h x ↦ Submodule.smul_mem _ r (h x) }
  d := LinearMap.llcomp k W N N 𝓝.d -
    LinearMap.lcomp k N (sg 𝓦.gr 1 ∘ₗ 𝓦.d) ∘ₗ LinearMap.llcomp k W N N 𝓝.sgn
  sgn := LinearMap.lcomp k N (sg 𝓦.gr 1) ∘ₗ LinearMap.llcomp k W N N 𝓝.sgn
  gr_le _ _ hG := FilModule.apply_mem_of_homogeneous 𝓦.gr fun i x hx ↦ 𝓝.gr_le _ (hG.1 i x hx)
  fil_succ_le q _ hG x := 𝓝.fil_succ_le q (hG x)
  smul_gr {i j a G} ha hG := ⟨𝓝.isHomog_smul ha hG.1, fun l b hb x ↦ by
    rw [LinearMap.smul_apply, hG.2 l b hb, LinearMap.smul_apply, smul_comm a, smul_smul,
      𝓐.comm ha hb, smul_assoc, negOnePow_smul_smul, mul_smul]
    congr 1; sign⟩
  smul_fil ha hG x := 𝓝.smul_fil ha (hG x)
  smul_fil_succ hi ha hG x := 𝓝.smul_fil_succ hi ha (hG x)
  d_gr hG := ⟨𝓝.isHomog_homD (fun _ _ hx ↦ 𝓦.d_mem hx) hG.1, homD_isLin 𝓦 𝓝 hG.1 hG.2⟩
  d_fil hG hq := 𝓝.homD_mem_fil (fun _ _ hx ↦ 𝓦.d_mem hx) hG.1 hq
  sgn_apply hG := 𝓝.homSgn_apply hG.1
  d_smul ha hG := 𝓝.homD_smul (fun _ _ hx ↦ 𝓦.d_mem hx) hG.1 ha
  d_d hG := 𝓝.homD_homD (fun _ _ hx ↦ 𝓦.d_mem hx) 𝓦.d_d hG.1

omit [IsScalarTower k A W] in
theorem homModule_d_apply {m : ℤ} {G : W →ₗ[k] N} (hG : G ∈ (homModule 𝓦 𝓝).gr m) (x : W) :
    (homModule 𝓦 𝓝).d G x = 𝓝.d (G x) - m.negOnePow • G (𝓦.d x) :=
  𝓝.homD_apply (fun _ _ hx ↦ 𝓦.d_mem hx) hG.1 x

variable {𝓦 𝓝}

omit [IsScalarTower k A W] in
/-- If `G` has values in the step `q` of the filtration and maps the generators of degree at least
`s` to the step `q + 1`, then it maps all elements of degree `s` to the step `q + 1`. -/
theorem homModule_apply_mem_fil_succ (𝓑 : DualBasis 𝓦.toGrModule) {m : ℤ} {q : ℕ} {G : W →ₗ[k] N}
    (hG : G ∈ (homModule 𝓦 𝓝).gr m) (hq : ∀ x, G x ∈ 𝓝.fil q) {s : ℤ}
    (h : ∀ i, s ≤ 𝓑.deg i → G (𝓑.e i) ∈ 𝓝.fil (q + 1)) {x : W} (hx : x ∈ 𝓦.gr s) :
    G x ∈ 𝓝.fil (q + 1) := by
  rw [← 𝓑.sum_coord x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine sum_mem fun i _ ↦ ?_
  have hc := 𝓑.coord_mem hx i
  rw [hG.2 _ _ hc]
  refine units_smul_mem _ _ ?_
  by_cases hi : s ≤ 𝓑.deg i
  · exact 𝓝.smul_fil hc (h i hi)
  · exact 𝓝.smul_fil_succ (by omega) hc (hq _)

/-- The linear map of degree `m` with the values `y i` for the generators is homogeneous. -/
theorem extend_mem_homModule_gr (𝓑 : DualBasis 𝓦.toGrModule) {m : ℤ} {y : 𝓑.I → N}
    (hy : ∀ i, y i ∈ 𝓝.gr (𝓑.deg i + m)) : 𝓑.extend m y ∈ (homModule 𝓦 𝓝).gr m :=
  ⟨𝓑.isHomog_extend 𝓝.smul_gr hy, fun _ _ ha x ↦ 𝓑.extend_smul _ y ha x⟩

theorem extend_mem_homModule_fil (𝓑 : DualBasis 𝓦.toGrModule) (m : ℤ) {q : ℕ} {y : 𝓑.I → N}
    (hy : ∀ i, y i ∈ 𝓝.fil q) : 𝓑.extend m y ∈ (homModule 𝓦 𝓝).fil q := fun x ↦ by
  rw [𝓑.extend_apply]
  exact sum_mem fun i _ ↦ 𝓝.smul_mem_fil _ (hy i)

/-- If the values for the generators lie in the step `q` of the filtration and are zero in the
degrees at least `s`, then the linear map sends all elements of degree at least `s` to the step
`q + 1`. -/
theorem extend_apply_mem_fil_succ (𝓑 : DualBasis 𝓦.toGrModule) (m : ℤ) {q : ℕ} {y : 𝓑.I → N}
    (hy : ∀ i, y i ∈ 𝓝.fil q) {s : ℤ} (hs : ∀ i, s ≤ 𝓑.deg i → y i = 0) {j : ℤ} (hj : s ≤ j) {x : W}
    (hx : x ∈ 𝓦.gr j) : 𝓑.extend m y x ∈ 𝓝.fil (q + 1) := by
  rw [𝓑.extend_apply]
  refine sum_mem fun i _ ↦ ?_
  by_cases hi : s ≤ 𝓑.deg i
  · simp only [hs i hi, smul_zero, zero_mem]
  · exact 𝓝.smul_fil_succ (by omega) (sg_mem (𝓑.coord_mem hx i) _) (hy i)

/-- The same property of the differential of the linear map. -/
theorem d_extend_apply_mem_fil_succ (𝓑 : DualBasis 𝓦.toGrModule) {m : ℤ} {q : ℕ} {y : 𝓑.I → N}
    (hy : ∀ i, y i ∈ 𝓝.gr (𝓑.deg i + m)) (hyq : ∀ i, y i ∈ 𝓝.fil q) {s : ℤ}
    (hs : ∀ i, s ≤ 𝓑.deg i → y i = 0) {j : ℤ} (hj : s ≤ j) {x : W} (hx : x ∈ 𝓦.gr j) :
    (homModule 𝓦 𝓝).d (𝓑.extend m y) x ∈ 𝓝.fil (q + 1) := by
  have hH := extend_mem_homModule_gr (𝓝 := 𝓝) 𝓑 hy
  rw [homModule_d_apply 𝓦 𝓝 hH]
  exact sub_mem (𝓝.d_fil (hH.1 _ _ hx) (extend_apply_mem_fil_succ 𝓑 m hyq hs hj hx))
    (units_smul_mem _ _ (extend_apply_mem_fil_succ 𝓑 m hyq hs (by omega) (𝓦.d_mem hx)))

/-- One step in the proof of relative acyclicity: if `G` maps the generators of degree larger than
`t` to the step `q + 1` of the filtration, then this can be achieved for the generators of degree
`t` by subtracting the boundary of a linear map which is zero on the other generators. -/
theorem acyclic_homModule_step (h𝓐 : 𝓐.IsNonneg) (𝓑 : DualBasis 𝓦.toGrModule) (h𝓝 : 𝓝.Acyclic)
    {m : ℤ} {q : ℕ} {G : W →ₗ[k] N} (hG : G ∈ (homModule 𝓦 𝓝).gr m) (hq : ∀ x, G x ∈ 𝓝.fil q)
    (hdG : ∀ x, (homModule 𝓦 𝓝).d G x ∈ 𝓝.fil (q + 1)) {t : ℤ}
    (h : ∀ i, t < 𝓑.deg i → G (𝓑.e i) ∈ 𝓝.fil (q + 1)) :
    ∃ y : 𝓑.I → N, (∀ i, y i ∈ 𝓝.gr (𝓑.deg i + (m - 1))) ∧ (∀ i, y i ∈ 𝓝.fil q) ∧
      (∀ i, 𝓑.deg i ≠ t → y i = 0) ∧
      ∀ i, t ≤ 𝓑.deg i →
        (G - (homModule 𝓦 𝓝).d (𝓑.extend (m - 1) y)) (𝓑.e i) ∈ 𝓝.fil (q + 1) := by
  have hy : ∀ i, ∃ y ∈ 𝓝.gr (𝓑.deg i + (m - 1)), y ∈ 𝓝.fil q ∧ (𝓑.deg i ≠ t → y = 0) ∧
      (𝓑.deg i = t → G (𝓑.e i) - 𝓝.d y ∈ 𝓝.fil (q + 1)) := by
    intro i
    by_cases hi : 𝓑.deg i = t
    · have h1 : 𝓝.d (G (𝓑.e i)) ∈ 𝓝.fil (q + 1) := by
        have h2 := hdG (𝓑.e i)
        rw [homModule_d_apply 𝓦 𝓝 hG] at h2
        have h3 : G (𝓦.d (𝓑.e i)) ∈ 𝓝.fil (q + 1) :=
          homModule_apply_mem_fil_succ 𝓑 hG hq (fun j hj ↦ h j (by omega)) (𝓦.d_mem (𝓑.e_mem i))
        have h4 := add_mem h2 (units_smul_mem _ m.negOnePow h3)
        rwa [sub_add_cancel] at h4
      obtain ⟨y, hy, hyq, hy'⟩ := h𝓝 (hG.1 _ _ (𝓑.e_mem i)) (hq _) h1
      exact ⟨y, by rwa [← add_sub_assoc], hyq, fun h ↦ absurd hi h, fun _ ↦ hy'⟩
    · exact ⟨0, zero_mem _, zero_mem _, fun _ ↦ rfl, fun h ↦ absurd h hi⟩
  choose y hy hyq hy0 hyt using hy
  refine ⟨y, hy, hyq, hy0, fun i hi ↦ ?_⟩
  have hy1 : ∀ i, t + 1 ≤ 𝓑.deg i → y i = 0 := fun i hi ↦ hy0 i (by omega)
  rw [LinearMap.sub_apply]
  rcases hi.lt_or_eq with hi | hi
  · exact sub_mem (h i hi) (d_extend_apply_mem_fil_succ 𝓑 hy hyq hy1 hi (𝓑.e_mem i))
  · rw [homModule_d_apply 𝓦 𝓝 (extend_mem_homModule_gr 𝓑 hy), ← sub_add]
    refine add_mem ?_ (units_smul_mem _ _
      (extend_apply_mem_fil_succ 𝓑 _ hyq hy1 (by omega) (𝓦.d_mem (𝓑.e_mem i))))
    have e : G (𝓑.e i) = 𝓑.extend m (fun j ↦ G (𝓑.e j)) (𝓑.e i) := by rw [𝓑.extend_eq hG.2]
    rw [e, 𝓑.extend_apply, 𝓑.extend_apply, Finsupp.sum, Finsupp.sum, map_sum,
      ← Finset.sum_sub_distrib]
    refine sum_mem fun j _ ↦ ?_
    have hc := 𝓑.coord_mem (𝓑.e_mem i) j
    rcases lt_trichotomy (𝓑.deg j) t with hj | hj | hj
    · rw [hy0 j hj.ne, smul_zero, map_zero, sub_zero]
      exact 𝓝.smul_fil_succ (by omega) (sg_mem hc _) (hq _)
    · rw [← hi, hj, sub_self] at hc
      rw [sg_apply hc, sg_apply hc, mul_zero, mul_zero, Int.negOnePow_zero, one_smul,
        𝓝.d_smul hc (hy j), Int.negOnePow_zero, one_smul, ← sub_sub, sub_right_comm,
        ← smul_sub]
      exact sub_mem (𝓝.smul_fil hc (hyt j hj))
        (𝓝.smul_fil_succ (by omega) (𝓐.d_mem hc) (hyq j))
    · rw [h𝓐 _ (by omega), Submodule.mem_bot] at hc
      rw [hc, map_zero, map_zero, zero_smul, zero_smul, map_zero, sub_zero]
      exact zero_mem _

/-- Relative acyclicity for linear maps, over an algebra `𝓐` without nonzero elements of negative
degree: if the graded pieces of `N` are acyclic and `W` is graded projective with generators in
degrees which are bounded above, then the graded pieces of `Hom (W, N)` are acyclic. The values for
the generators are found by descending induction on their degree. -/
theorem acyclic_homModule (h𝓐 : 𝓐.IsNonneg) (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove)
    (h𝓝 : 𝓝.Acyclic) : (homModule 𝓦 𝓝).Acyclic := by
  intro m q G hG hq hdG
  obtain ⟨b, hb⟩ := h𝓑
  -- the values which are correct for the generators of degree larger than `b - n`
  let T (n : ℕ) : Type _ := {y : 𝓑.I → N // (∀ i, y i ∈ 𝓝.gr (𝓑.deg i + (m - 1))) ∧
    (∀ i, y i ∈ 𝓝.fil q) ∧ ∀ i, b - n < 𝓑.deg i →
      (G - (homModule 𝓦 𝓝).d (𝓑.extend (m - 1) y)) (𝓑.e i) ∈ 𝓝.fil (q + 1)}
  have step : ∀ (n : ℕ) (y : T n), ∃ y' : T (n + 1), ∀ i, b - n < 𝓑.deg i → y'.1 i = y.1 i := by
    rintro n ⟨y, hy, hyq, h⟩
    have hH := extend_mem_homModule_gr (𝓝 := 𝓝) 𝓑 hy
    have hdH : (homModule 𝓦 𝓝).d (𝓑.extend (m - 1) y) ∈ (homModule 𝓦 𝓝).gr m := by
      simpa using (homModule 𝓦 𝓝).d_gr hH
    have hd : (homModule 𝓦 𝓝).d (G - (homModule 𝓦 𝓝).d (𝓑.extend (m - 1) y)) =
        (homModule 𝓦 𝓝).d G := by
      rw [map_sub, (homModule 𝓦 𝓝).d_d hH, sub_zero]
    obtain ⟨z, hz, hzq, hz0, h'⟩ := acyclic_homModule_step h𝓐 𝓑 h𝓝 (sub_mem hG hdH)
      (sub_mem hq ((homModule 𝓦 𝓝).d_fil hH (extend_mem_homModule_fil 𝓑 _ hyq)))
      (by rw [hd]; exact hdG) h
    refine ⟨⟨y + z, fun i ↦ add_mem (hy i) (hz i), fun i ↦ add_mem (hyq i) (hzq i),
      fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩
    · rw [𝓑.extend_add, map_add, ← sub_sub]
      refine h' i ?_
      push_cast at hi
      omega
    · exact (congrArg (y i + ·) (hz0 i hi.ne')).trans (add_zero _)
  obtain ⟨y, hy⟩ : ∃ y : ∀ n, T n, ∀ (n : ℕ) i, b - n < 𝓑.deg i → (y (n + 1)).1 i = (y n).1 i :=
    ⟨fun n ↦ Nat.rec ⟨0, fun _ ↦ zero_mem _, fun _ ↦ zero_mem _, fun i hi ↦ by
      have := hb i
      simp only [Nat.cast_zero, sub_zero] at hi
      omega⟩ (fun n y ↦ (step n y).choose) n, fun n ↦ (step n _).choose_spec⟩
  have hy' : ∀ i (n p : ℕ), b - n < 𝓑.deg i → (y (n + p)).1 i = (y n).1 i := by
    intro i n p hi
    induction p with
    | zero => rfl
    | succ p ih => rw [← add_assoc, hy (n + p) i (by push_cast; omega), ih]
  -- the value for a generator does not change any more after its degree has been reached
  let Y (i : 𝓑.I) : N := (y (b - 𝓑.deg i + 1).toNat).1 i
  have hY : ∀ i, Y i ∈ 𝓝.gr (𝓑.deg i + (m - 1)) := fun i ↦ (y _).2.1 i
  have hYq : ∀ i, Y i ∈ 𝓝.fil q := fun i ↦ (y _).2.2.1 i
  have hYn : ∀ (n : ℕ) i, b - n < 𝓑.deg i → Y i = (y n).1 i := fun n i hi ↦ by
    have := hb i
    obtain ⟨p, rfl⟩ : ∃ p, n = (b - 𝓑.deg i + 1).toNat + p :=
      ⟨n - (b - 𝓑.deg i + 1).toNat, by omega⟩
    exact (hy' i _ p (by omega)).symm
  have hH := extend_mem_homModule_gr (𝓝 := 𝓝) 𝓑 hY
  have hdH : (homModule 𝓦 𝓝).d (𝓑.extend (m - 1) Y) ∈ (homModule 𝓦 𝓝).gr m := by
    simpa using (homModule 𝓦 𝓝).d_gr hH
  have hHq := extend_mem_homModule_fil 𝓑 (m - 1) hYq
  refine ⟨_, hH, hHq, FilModule.apply_mem_of_homogeneous 𝓦.gr fun s x hx ↦ ?_⟩
  refine homModule_apply_mem_fil_succ 𝓑 (sub_mem hG hdH)
    (sub_mem hq ((homModule 𝓦 𝓝).d_fil hH hHq)) (fun i _ ↦ ?_) hx
  -- compare with the values which are correct for this generator
  have := hb i
  set n := (b - 𝓑.deg i + 1).toNat with hn
  have e : 𝓑.extend (m - 1) Y = 𝓑.extend (m - 1) (y n).1 + 𝓑.extend (m - 1) (Y - (y n).1) := by
    rw [← 𝓑.extend_add, add_sub_cancel]
  rw [e, map_add, ← sub_sub, LinearMap.sub_apply]
  refine sub_mem ((y n).2.2.2 i (by omega)) (d_extend_apply_mem_fil_succ 𝓑
    (fun j ↦ sub_mem (hY j) ((y n).2.1 j)) (fun j ↦ sub_mem (hYq j) ((y n).2.2.1 j))
    (s := 𝓑.deg i) (fun j hj ↦ ?_) le_rfl (𝓑.e_mem i))
  exact sub_eq_zero.2 (hYn n j (by omega))

end Hom

section PolDer

variable {U : Type*} [AddCommGroup U] [Module k U] {𝒰 : ℤ → Submodule k U} [Decomposition 𝒰]

/-- Splitting off a letter commutes with the extension of an operator `δ` of degree one on letters
to words, where `δ` acts on the letter which is split off and on the remaining letters. -/
theorem GSym.pol_apply_der {δ : U →ₗ[k] U} (hδ : IsHomog 𝒰 𝒰 1 δ) (c : GSym 𝒰) :
    pol (der δ c) = (LinearMap.rTensor (GSym 𝒰) δ + TensorProduct.map (sg 𝒰 1) (der δ) :
      U ⊗[k] GSym 𝒰 →ₗ[k] U ⊗[k] GSym 𝒰) (pol c) := by
  suffices key : ∀ T : U ⊗[k] GSym 𝒰 →ₗ[k] U ⊗[k] GSym 𝒰,
      (∀ y c, T (y ⊗ₜ c) = δ y ⊗ₜ c + sg 𝒰 1 y ⊗ₜ der δ c) → pol (der δ c) = T (pol c) from
    key _ fun _ _ ↦ rfl
  intro T hT
  refine LinearMap.congr_fun (f := pol ∘ₗ der δ) (g := T ∘ₗ pol)
    (GSym.hom_ext (by simp) fun i x hx c hc ↦ ?_) c
  have h : T ∘ₗ signMul 𝒰 x = signMul 𝒰 (δ x) + i.negOnePow • (signMul 𝒰 x ∘ₗ T) :=
    tensor_ext 𝒰 fun j y hy c ↦ by
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, hT, map_add,
        signMul_tmul hx, signMul_tmul (hδ i x hx), der_ι_mul hδ hx, sg_apply hy,
        sg_apply (hδ j y hy), map_units_smul, TensorProduct.tmul_add, smul_add, add_mul, mul_add,
        one_mul, mul_one, Int.negOnePow_add, mul_smul]
      rcases Int.units_eq_one_or i.negOnePow with h₁ | h₁ <;>
        rcases Int.units_eq_one_or j.negOnePow with h₂ | h₂ <;>
        rcases Int.units_eq_one_or (i * j).negOnePow with h₃ | h₃ <;>
        simp only [h₁, h₂, h₃, one_smul, Units.neg_smul, TensorProduct.neg_tmul,
          TensorProduct.tmul_neg, neg_neg] <;> abel
  have h' := LinearMap.congr_fun h (pol c)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply] at h' hc ⊢
  rw [der_ι_mul hδ hx, map_add, map_units_smul, pol_ι_mul, pol_ι_mul, pol_ι_mul, hc, map_add, hT,
    h', sg_apply hx, one_mul]
  rcases Int.units_eq_one_or i.negOnePow with h₁ | h₁ <;>
    simp only [h₁, one_smul, Units.neg_smul, TensorProduct.neg_tmul] <;> abel

end PolDer

section Fun

omit [IsScalarTower k A W] [Module A N] [IsScalarTower k A N] in
/-- The symmetrization commutes with signs. -/
theorem GSym.symm_units_smul_apply {𝓦 : GrModule 𝓐 W} (u : ℤˣ) (G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] N)
    (c : GSym 𝓦.gr) : GSym.symm (u • G) c = u • GSym.symm G c := by
  have h : TensorProduct.lift (u • G) = u • TensorProduct.lift G :=
    TensorProduct.ext' fun x c ↦ rfl
  rw [GSym.symm, GSym.symm, LinearMap.comp_apply, LinearMap.comp_apply, h, LinearMap.smul_apply]

omit [IsScalarTower k A W] [Module A N] [IsScalarTower k A N] in
/-- The symmetrization on the image of a word under the extension of an operator of degree one. -/
theorem GSym.symm_apply_der {𝓦 : GrModule 𝓐 W} {δ : W →ₗ[k] W} (hδ : IsHomog 𝓦.gr 𝓦.gr 1 δ)
    (G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] N) (c : GSym 𝓦.gr) :
    GSym.symm (G ∘ₗ δ + (G ∘ₗ sg 𝓦.gr 1).compl₂ (der δ)) c = GSym.symm G (der δ c) := by
  rw [GSym.symm, GSym.symm, LinearMap.comp_apply, LinearMap.comp_apply, pol_apply_der hδ,
    ← LinearMap.comp_apply (TensorProduct.lift G)]
  exact LinearMap.congr_fun (TensorProduct.ext' fun x c ↦ by simp) _

variable (𝓦 : DGModule 𝓐 W) (𝓝 : FilModule 𝓐 N)

omit [IsScalarTower k A W] in
/-- The extension of the differential of `𝓦` to words has degree one. -/
theorem isHomog_der_d : IsHomog (GSym.gr 𝓦.gr) (GSym.gr 𝓦.gr) 1 (der 𝓦.d) :=
  isHomog_der fun _ _ hx ↦ 𝓦.d_mem hx

omit [IsScalarTower k A W] [IsScalarTower k A N] in
/-- The differential of a multilinear map over the graded algebra is multilinear. -/
theorem homD_isLin_der {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] N} (hf : IsHomog (GSym.gr 𝓦.gr) 𝓝.gr m f)
    (hf' : IsLin 𝓦.toGrModule m f) :
    IsLin 𝓦.toGrModule (m + 1) (𝓝.homD (GSym.gr 𝓦.gr) (der 𝓦.d) f) := by
  have hd : IsHomog 𝓦.gr 𝓦.gr 1 𝓦.d := fun _ _ hx ↦ 𝓦.d_mem hx
  intro i a ha x c
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp only [smul_zero, map_zero, zero_mul]
  | add x y hx hy =>
    rw [smul_add, map_add (ι _), map_add (ι _), add_mul (ι _ _), add_mul (ι _ _), map_add, map_add,
      hx, hy, smul_add, smul_add]
  | @homogeneous j x =>
    obtain ⟨x, hx⟩ := x
    induction c using Decomposition.inductionOn (GSym.gr 𝓦.gr) with
    | zero => simp only [mul_zero, map_zero, smul_zero]
    | add c c' h h' => rw [mul_add, mul_add, map_add, map_add, h, h', smul_add, smul_add]
    | @homogeneous l c =>
      obtain ⟨c, hc⟩ := c
      change 𝓝.homD (GSym.gr 𝓦.gr) (der 𝓦.d) f (ι 𝓦.gr (a • x) * c) =
        ((m + 1) * i).negOnePow • a • 𝓝.homD (GSym.gr 𝓦.gr) (der 𝓦.d) f (ι 𝓦.gr x * c)
      have e : f (ι 𝓦.gr (𝓦.d (a • x)) * c) = (m * (i + 1)).negOnePow • 𝓐.d a • f (ι 𝓦.gr x * c) +
          (i + m * i).negOnePow • a • f (ι 𝓦.gr (𝓦.d x) * c) := by
        rw [𝓦.d_smul ha, map_add, add_mul, map_add, map_units_smul, smul_mul_assoc, map_units_smul,
          hf' (𝓐.d_mem ha), hf' ha, negOnePow_smul_smul]
      rw [𝓝.homD_apply (isHomog_der_d 𝓦) hf, 𝓝.homD_apply (isHomog_der_d 𝓦) hf, hf' ha,
        map_units_smul, 𝓝.d_smul ha (hf _ _ (ι_mul_mem_gr hx hc)), der_ι_mul hd hx,
        der_ι_mul hd (𝓦.smul_mem ha hx), map_add f, map_add f, e, map_units_smul f,
        map_units_smul f, hf' ha]
      simp only [smul_add, smul_sub, negOnePow_smul_smul, smul_comm a (Int.negOnePow _)]
      rw [negOnePow_congr (a := m + m * (i + 1)) (b := m * i) (by
          simp only [Int.even_add, Int.even_sub, Int.even_mul, Int.not_even_one]; tauto),
        show m * i + i = (m + 1) * i by ring, show m + (i + m * i) = (m + 1) * i + m by ring,
        show m + (1 * (i + j) + m * i) = (m + 1) * i + (m + 1 * j) by ring]
      abel

/-- The filtered dg module of multilinear maps on words with `n` letters. The elements of degree `m`
are the maps `f` of degree `m` which are multilinear over the graded algebra (`IsLin`) and vanish on
words whose number of letters is not `n`. The differential is `d f = d ∘ f - (-1) ^ m f ∘ d`. -/
noncomputable def funModule (n : ℕ) : FilModule 𝓐 (GSym 𝓦.gr →ₗ[k] N) where
  gr m :=
    { carrier := {f | IsHomog (GSym.gr 𝓦.gr) 𝓝.gr m f ∧ IsLin 𝓦.toGrModule m f ∧
        ∀ s, s ≠ n → ∀ c ∈ ar 𝓦.gr s, f c = 0}
      add_mem' := fun {f g} h h' ↦ ⟨h.1.add h'.1, h.2.1.add h'.2.1, fun s hs c hc ↦ by
        rw [LinearMap.add_apply, h.2.2 s hs c hc, h'.2.2 s hs c hc, add_zero]⟩
      zero_mem' := ⟨isHomog_zero m, IsLin.zero, fun _ _ _ _ ↦ rfl⟩
      smul_mem' := fun r f h ↦ ⟨h.1.smul r, h.2.1.smul r, fun s hs c hc ↦ by
        rw [LinearMap.smul_apply, h.2.2 s hs c hc, smul_zero]⟩ }
  fil q :=
    { carrier := {f | ∀ c, f c ∈ 𝓝.fil q}
      add_mem' := fun h h' x ↦ add_mem (h x) (h' x)
      zero_mem' := fun _ ↦ zero_mem _
      smul_mem' := fun r _ h x ↦ Submodule.smul_mem _ r (h x) }
  d := LinearMap.llcomp k (GSym 𝓦.gr) N N 𝓝.d -
    LinearMap.lcomp k N (sg (GSym.gr 𝓦.gr) 1 ∘ₗ der 𝓦.d) ∘ₗ LinearMap.llcomp k (GSym 𝓦.gr) N N 𝓝.sgn
  sgn := LinearMap.lcomp k N (sg (GSym.gr 𝓦.gr) 1) ∘ₗ LinearMap.llcomp k (GSym 𝓦.gr) N N 𝓝.sgn
  gr_le _ _ hf := FilModule.apply_mem_of_homogeneous (GSym.gr 𝓦.gr) fun i x hx ↦
    𝓝.gr_le _ (hf.1 i x hx)
  fil_succ_le q _ hf c := 𝓝.fil_succ_le q (hf c)
  smul_gr {i j a f} ha hf := ⟨𝓝.isHomog_smul ha hf.1, fun l b hb x c ↦ by
      rw [LinearMap.smul_apply, hf.2.1 hb, LinearMap.smul_apply, smul_comm a, smul_smul,
        𝓐.comm ha hb, smul_assoc, negOnePow_smul_smul, mul_smul]
      congr 1; sign,
    fun s hs c hc ↦ by rw [LinearMap.smul_apply, hf.2.2 s hs c hc, smul_zero]⟩
  smul_fil ha hf c := 𝓝.smul_fil ha (hf c)
  smul_fil_succ hi ha hf c := 𝓝.smul_fil_succ hi ha (hf c)
  d_gr hf := ⟨𝓝.isHomog_homD (isHomog_der_d 𝓦) hf.1, homD_isLin_der 𝓦 𝓝 hf.1 hf.2.1,
    fun s hs c hc ↦ by
      refine (𝓝.homD_apply (isHomog_der_d 𝓦) hf.1 c).trans ?_
      rw [hf.2.2 s hs c hc, hf.2.2 s hs _ (der_mem_ar _ hc), map_zero, smul_zero, sub_zero]⟩
  d_fil hf hq := 𝓝.homD_mem_fil (isHomog_der_d 𝓦) hf.1 hq
  sgn_apply hf := 𝓝.homSgn_apply hf.1
  d_smul ha hf := 𝓝.homD_smul (isHomog_der_d 𝓦) hf.1 ha
  d_d hf := 𝓝.homD_homD (isHomog_der_d 𝓦) (der_der (fun _ _ hx ↦ 𝓦.d_mem hx) 𝓦.d_d) hf.1

omit [IsScalarTower k A W] in
theorem funModule_d_apply {n : ℕ} {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] N}
    (hf : f ∈ (funModule 𝓦 𝓝 n).gr m) (c : GSym 𝓦.gr) :
    (funModule 𝓦 𝓝 n).d f c = 𝓝.d (f c) - m.negOnePow • f (der 𝓦.d c) :=
  𝓝.homD_apply (isHomog_der_d 𝓦) hf.1 c

omit [IsScalarTower k A W] in
theorem curry_mem_gr {n : ℕ} {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] N}
    (hf : f ∈ (funModule 𝓦 𝓝 (n + 1)).gr m) :
    curry f ∈ (homModule 𝓦 (funModule 𝓦 𝓝 n)).gr m := by
  refine ⟨fun i x hx ↦ ?_, fun i a ha x ↦ LinearMap.ext fun c ↦ hf.2.1 ha x c⟩
  rw [add_comm]
  exact ⟨isHomog_curry hf.1 hx, hf.2.1.curry hx, fun s hs c hc ↦
    hf.2.2 (s + 1) (by omega) _ (ι_mul_mem_ar hx hc)⟩

omit [IsScalarTower k A W] in
theorem curry_d {n : ℕ} {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] N}
    (hf : f ∈ (funModule 𝓦 𝓝 (n + 1)).gr m) :
    (homModule 𝓦 (funModule 𝓦 𝓝 n)).d (curry f) = curry ((funModule 𝓦 𝓝 (n + 1)).d f) := by
  have h := curry_mem_gr 𝓦 𝓝 hf
  refine hom_ext_of_mem (𝒲 := 𝓦.gr) fun i x hx ↦ LinearMap.ext fun c ↦ ?_
  rw [homModule_d_apply 𝓦 _ h, LinearMap.sub_apply, LinearMap.smul_apply,
    funModule_d_apply 𝓦 𝓝 (h.1 i x hx), GSym.curry_apply, GSym.curry_apply, GSym.curry_apply,
    GSym.curry_apply,
    funModule_d_apply 𝓦 𝓝 hf, der_ι_mul (fun _ _ hx ↦ 𝓦.d_mem hx) hx, map_add, map_units_smul,
    smul_add, negOnePow_smul_smul, show m + 1 * i = i + m by ring]
  abel

omit [IsScalarTower k A W] in
theorem symm_mem_gr {n : ℕ} {m : ℤ} {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] N}
    (hG : G ∈ (homModule 𝓦 (funModule 𝓦 𝓝 n)).gr m) :
    symm G ∈ (funModule 𝓦 𝓝 (n + 1)).gr m := by
  have h : ∀ i, ∀ x ∈ 𝓦.gr i, G x ∈ (funModule 𝓦 𝓝 n).gr (m + i) := fun i x hx ↦ by
    rw [add_comm]; exact hG.1 i x hx
  refine ⟨isHomog_symm fun i x hx ↦ (h i x hx).1,
    isLin_symm (fun i a ha x c ↦ LinearMap.congr_fun (hG.2 i a ha x) c)
      fun i x hx ↦ (h i x hx).2.1, fun s hs c hc ↦ symm_eq_zero (fun x s hs c hc ↦ ?_) hs hc⟩
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | homogeneous x => exact (h _ _ x.2).2.2 s hs c hc
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]

omit [IsScalarTower k A W] in
theorem symm_mem_fil {n q : ℕ} {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] N}
    (hG : G ∈ (homModule 𝓦 (funModule 𝓦 𝓝 n)).fil q) :
    symm G ∈ (funModule 𝓦 𝓝 (n + 1)).fil q :=
  symm_mem fun x c ↦ hG x c

omit [IsScalarTower k A W] in
theorem symm_d {n : ℕ} {m : ℤ} {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] N}
    (hG : G ∈ (homModule 𝓦 (funModule 𝓦 𝓝 n)).gr m) :
    symm ((homModule 𝓦 (funModule 𝓦 𝓝 n)).d G) = (funModule 𝓦 𝓝 (n + 1)).d (symm G) := by
  have hd : IsHomog 𝓦.gr 𝓦.gr 1 𝓦.d := fun _ _ hx ↦ 𝓦.d_mem hx
  have e : (homModule 𝓦 (funModule 𝓦 𝓝 n)).d G = G.compr₂ 𝓝.d -
      m.negOnePow • (G ∘ₗ 𝓦.d + (G ∘ₗ sg 𝓦.gr 1).compl₂ (der 𝓦.d)) := by
    refine hom_ext_of_mem (𝒲 := 𝓦.gr) fun i x hx ↦ LinearMap.ext fun c ↦ ?_
    rw [homModule_d_apply 𝓦 _ hG, LinearMap.sub_apply, LinearMap.smul_apply,
      funModule_d_apply 𝓦 𝓝 (hG.1 i x hx)]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]
    rw [sg_apply hx, map_units_smul, LinearMap.smul_apply, smul_add, negOnePow_smul_smul,
      show m + 1 * i = i + m by ring]
    abel
  ext c
  rw [funModule_d_apply 𝓦 𝓝 (symm_mem_gr 𝓦 𝓝 hG), e, symm_sub, LinearMap.sub_apply, symm_comp,
    symm_units_smul_apply, symm_apply_der hd]

end Fun

omit [IsScalarTower k A W] in
/-- The map `c ↦ ε c • y`, where `ε` is the counit, is homogeneous of the degree of `y`. -/
theorem isHomog_counit_smulRight {𝒲 : ℤ → Submodule k W} {S : ℤ → Submodule k N} {m : ℤ} {y : N}
    (hy : y ∈ S m) : IsHomog (GSym.gr 𝒲) S m ((counit 𝒲).smulRight y) :=
  fun _ _ hc ↦ counit_smul_mem hc hy

/-- The counit vanishes on words with at least one letter. -/
theorem counit_eq_zero_of_mem_ar {𝒲 : ℤ → Submodule k W} {n : ℕ} (hn : n ≠ 0) {c : GSym 𝒲}
    (hc : c ∈ ar 𝒲 n) : counit 𝒲 c = 0 := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    cases hl with
    | one => simp at hn
    | cons _ _ => rw [counit_ι_mul]

omit [IsScalarTower k A W] in
/-- Relative acyclicity for multilinear maps in no variables: these are the elements of `N`. -/
theorem acyclic_funModule_zero (𝓦 : DGModule 𝓐 W) {𝓝 : FilModule 𝓐 N} (h𝓝 : 𝓝.Acyclic) :
    (funModule 𝓦 𝓝 0).Acyclic := by
  intro m q f hf hq hdf
  have h1 := hdf 1
  rw [funModule_d_apply 𝓦 𝓝 hf, der_one, map_zero, smul_zero, sub_zero] at h1
  have hf1 := hf.1 0 1 (one_mem_wt _)
  rw [zero_add] at hf1
  obtain ⟨y, hy, hyq, h⟩ := h𝓝 hf1 (hq 1) h1
  have hg : (counit 𝓦.gr).smulRight y ∈ (funModule 𝓦 𝓝 0).gr (m - 1) :=
    ⟨isHomog_counit_smulRight hy, fun i a _ x c ↦ by simp, fun s hs c hc ↦ by
      rw [LinearMap.smulRight_apply, counit_eq_zero_of_mem_ar hs hc, zero_smul]⟩
  have hdg : (funModule 𝓦 𝓝 0).d ((counit 𝓦.gr).smulRight y) ∈ (funModule 𝓦 𝓝 0).gr m := by
    simpa using (funModule 𝓦 𝓝 0).d_gr hg
  refine ⟨_, hg, fun c ↦ Submodule.smul_mem _ _ hyq, fun c ↦ ?_⟩
  induction c using Decomposition.inductionOn (ar 𝓦.gr) with
  | zero => rw [map_zero]; exact zero_mem _
  | add c c' hc hc' => rw [map_add]; exact add_mem hc hc'
  | @homogeneous s c =>
    obtain ⟨c, hc⟩ := c
    by_cases hs : s = 0
    · subst hs
      change (f - (funModule 𝓦 𝓝 0).d ((counit 𝓦.gr).smulRight y)) c ∈ _
      rw [eq_counit_smul_one hc, map_smul]
      refine Submodule.smul_mem _ _ ?_
      rw [LinearMap.sub_apply, funModule_d_apply 𝓦 𝓝 hg, der_one, map_zero, smul_zero, sub_zero,
        LinearMap.smulRight_apply, counit_one, one_smul]
      exact h
    · rw [(sub_mem hf hdg).2.2 s hs c hc]
      exact zero_mem _

/-- **Relative acyclicity** of the graded pieces. Lemma `lem:relative-acyclicity` follows from it,
see `AdaptedResolution.relative_acyclicity`. Let `k` contain the rational numbers, and let `𝓐` have
no nonzero elements of negative degree. If the graded pieces of the filtration of `N` are acyclic
and `W` is graded projective with generators in degrees which are bounded above, then the graded
pieces of the complex of symmetric multilinear maps `W × ⋯ × W → N` in `n` variables are acyclic. -/
theorem acyclic_funModule [Algebra ℚ k] {𝓦 : DGModule 𝓐 W} {𝓝 : FilModule 𝓐 N}
    (h𝓐 : 𝓐.IsNonneg) (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove) (h𝓝 : 𝓝.Acyclic) (n : ℕ) :
    (funModule 𝓦 𝓝 n).Acyclic := by
  induction n with
  | zero => exact acyclic_funModule_zero 𝓦 h𝓝
  | succ n ih =>
    intro m q f hf hq hdf
    obtain ⟨G, hG, hGq, h⟩ := acyclic_homModule h𝓐 𝓑 h𝓑 ih (curry_mem_gr 𝓦 𝓝 hf)
      (fun x c ↦ hq _) (by rw [curry_d 𝓦 𝓝 hf]; exact fun x c ↦ hdf _)
    have hs := symm_mem_fil 𝓦 𝓝 h
    have e : symm (curry f) = (n + 1) • f := hom_ext_ar fun s c hc ↦ by
      rw [symm_curry f hc, LinearMap.smul_apply]
      by_cases hs : s = n + 1
      · rw [hs]
      · rw [hf.2.2 s hs c hc, smul_zero, smul_zero]
    rw [symm_sub, symm_d 𝓦 𝓝 hG, e] at hs
    set r : k := algebraMap ℚ k ((n + 1 : ℚ)⁻¹) with hr
    have hr' : r • ((n + 1) • f) = f := by
      rw [← Nat.cast_smul_eq_nsmul k, smul_smul, hr, ← map_natCast (algebraMap ℚ k), ← map_mul,
        Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ n.cast_add_one_ne_zero, map_one, one_smul]
    refine ⟨r • symm G, Submodule.smul_mem _ r (symm_mem_gr 𝓦 𝓝 hG),
      Submodule.smul_mem _ r (symm_mem_fil 𝓦 𝓝 hGq), ?_⟩
    have := Submodule.smul_mem _ r hs
    rwa [smul_sub, hr', ← map_smul] at this

end HolFol
