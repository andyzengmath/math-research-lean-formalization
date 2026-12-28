module

public import HolFol.Dolbeault

/-!
# Existence of adapted resolutions

Let `𝓛 = A ⊗ L₀` be a dg module over an algebra of forms, and let `V → L₀` be a finite resolution of
`L₀` by projective modules over `A₀`. Then `A ⊗ V` has a differential for which `A ⊗ V → 𝓛` is an
adapted resolution. This is the algebraic part of Theorem `thm:adapted-resolution`. In the paper the
finite resolution and the differential, which is a flat `ℤ`-connection, come from results of Bismut,
Shen and Wei.

The differential is constructed by induction on the form degree. One starts with the sum of the
differential of `V`, a connection on the projective modules and a correction, such that this
operator is compatible with the differential of `𝓛`. Its square has values in the kernel of the
augmentation. One changes the operator so that its square vanishes in one more form degree in each
step. This is possible because the kernel is exact.

For the induction we also use the graded algebra `𝓐` with the differential zero, `Cdga.forgetD`.
Over this algebra `A ⊗ V`, with the differential `1 ⊗ d₀`, is an adapted resolution of `A ⊗ L₀` with
the differential zero, and the results on adapted resolutions apply to it.

* `HolFol.AdaptedResolution.tensorSplit`: this resolution;
* `HolFol.AdaptedResolution.IsSuperconn`: the operators on `A ⊗ V` which have all properties of the
  differential except that their square is zero;
* `HolFol.AdaptedResolution.exists_isSuperconn`: there is such an operator;
* `HolFol.AdaptedResolution.IsSuperconn.exists_succ`: one step of the induction;
* `HolFol.exists_adaptedResolution`: the theorem.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

section ForgetD

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M]

/-- The graded-commutative algebra `𝓐` with the differential zero. -/
abbrev Cdga.forgetD (𝓐 : Cdga k A) : Cdga k A where
  gr := 𝓐.gr
  d := 0
  comm := 𝓐.comm
  d_mem _ := zero_mem _
  d_mul _ _ := by simp
  d_d _ := rfl

/-- The graded module `𝓜` with the differential zero. -/
abbrev DGModule.forgetD {𝓐 : Cdga k A} (𝓜 : DGModule 𝓐 M) : DGModule 𝓐.forgetD M where
  gr := 𝓜.gr
  smul_mem := 𝓜.smul_mem
  d := 0
  d_mem _ := zero_mem _
  d_smul _ _ := by simp
  d_d _ := rfl

theorem Cdga.IsFormAlgebra.forgetD {A₀ : Type*} [CommRing A₀] [Algebra A₀ A] {𝓐 : Cdga k A}
    (h : 𝓐.IsFormAlgebra A₀) : 𝓐.forgetD.IsFormAlgebra A₀ :=
  ⟨h.isNonneg, h.bounded, h.flat, h.algebraMap_mem⟩

/-- Over the algebra without its differential, the differential of a dg module is linear over `A` up
to signs. -/
theorem DGModule.forgetD_d_smul {𝓐 : Cdga k A} (𝓜 : DGModule 𝓐.forgetD M) {i : ℤ} {a : A}
    (ha : a ∈ 𝓐.gr i) (x : M) : 𝓜.d (a • x) = i.negOnePow • a • 𝓜.d x := by
  rw [𝓜.d_smul ha]; simp

theorem DGModule.forgetD_d_mem_posPart {𝓐 : Cdga k A} (𝓜 : DGModule 𝓐.forgetD M) {x : M}
    (hx : x ∈ 𝓐.posPart M) : 𝓜.d x ∈ 𝓐.posPart M :=
  Cdga.posPart_le (S := (𝓐.posPart M).comap 𝓜.d) (fun i hi a ha x ↦ by
    rw [Submodule.mem_comap, 𝓜.forgetD_d_smul ha]
    exact units_smul_mem _ _ (Cdga.smul_mem_posPart hi ha _)) hx

end ForgetD

section CoordD

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {𝓦 : GrModule 𝓐.forgetD W}

/-- The connection `x ↦ ∑ i, d xᵢ • eᵢ` which differentiates the coordinates `xᵢ` of `x`. -/
noncomputable def DualBasis.coordD (𝓑 : DualBasis 𝓦) : W →ₗ[k] W :=
  (Finsupp.lsum k fun i ↦ ((LinearMap.toSpanSingleton A W (𝓑.e i)).restrictScalars k) ∘ₗ 𝓐.d) ∘ₗ
    𝓑.coord.restrictScalars k

theorem DualBasis.coordD_apply (𝓑 : DualBasis 𝓦) (x : W) :
    𝓑.coordD x = (𝓑.coord x).sum fun i a ↦ 𝓐.d a • 𝓑.e i := rfl

theorem DualBasis.coordD_smul (𝓑 : DualBasis 𝓦) {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (x : W) :
    𝓑.coordD (a • x) = 𝓐.d a • x + i.negOnePow • a • 𝓑.coordD x := by
  have e : 𝓐.d a • x = (𝓑.coord x).sum fun ν b ↦ (𝓐.d a * b) • 𝓑.e ν := by
    conv_lhs => rw [← 𝓑.sum_coord x]
    rw [Finsupp.linearCombination_apply, Finsupp.smul_sum]
    simp only [mul_smul]
  rw [e, coordD_apply, coordD_apply, map_smul, Finsupp.sum_smul_index' (fun ν ↦ by simp),
    Finsupp.smul_sum, Finsupp.smul_sum, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun ν _ ↦ ?_
  rw [smul_eq_mul, 𝓐.d_mul ha, add_smul, smul_assoc, mul_smul a]

theorem DualBasis.coordD_mem (𝓑 : DualBasis 𝓦) {j : ℤ} {x : W} (hx : x ∈ 𝓦.gr j) :
    𝓑.coordD x ∈ 𝓦.gr (j + 1) := by
  rw [coordD_apply]
  refine Submodule.sum_mem _ fun ν _ ↦ ?_
  have h := 𝓦.smul_mem (𝓐.d_mem (𝓑.coord_mem hx ν)) (𝓑.e_mem ν)
  rwa [show j - 𝓑.deg ν + 1 + 𝓑.deg ν = j + 1 by ring] at h

theorem DualBasis.coordD_mem_posPart (𝓑 : DualBasis 𝓦) (h : 𝓐.IsNonneg) (x : W) :
    𝓑.coordD x ∈ 𝓐.posPart W := by
  refine FilModule.apply_mem_of_homogeneous 𝓦.gr (fun j x hx ↦ ?_) x
  rw [coordD_apply]
  refine Submodule.sum_mem _ fun ν _ ↦ ?_
  change 𝓐.d (𝓑.coord x ν) • 𝓑.e ν ∈ 𝓐.posPart W
  have hν : 𝓑.coord x ν ∈ 𝓐.gr (j - 𝓑.deg ν) := 𝓑.coord_mem hx ν
  by_cases hj : j - 𝓑.deg ν < 0
  · rw [h _ hj, Submodule.mem_bot] at hν
    rw [hν, map_zero, zero_smul]; exact zero_mem _
  · exact Cdga.smul_mem_posPart (by omega) (𝓐.d_mem hν) _

end CoordD

namespace AdaptedResolution

section Superconnection

variable {k A A₀ : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
variable [Module A₀ W] [IsScalarTower A₀ A W] [Module A₀ M] [IsScalarTower A₀ A M]
variable {V L₀ : Type*} [AddCommGroup V] [Module A₀ V] [AddCommGroup L₀] [Module A₀ L₀]
variable {t : ℤ}

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem relFil_le_posPart {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M}
    (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓜) {q : ℤ} (hq : 1 ≤ q) : R.relFil q ≤ 𝓐.posPart W :=
  R.relFil_le_of fun i j hi a ha v _ _ ↦ Cdga.smul_mem_posPart (by omega) ha _

variable {𝓦 : DGModule 𝓐.forgetD W} {𝓛 : DGModule 𝓐 M}

/-- Let `R : 𝓦 → 𝓛` be an adapted resolution over the algebra `𝓐` without its differential. The
operator `D` on `𝓦` has the properties of the differential of an adapted resolution over `𝓐`, except
that its square need not be zero: it has degree one, satisfies the Leibniz rule, commutes with the
projection to `𝓛`, and it is `1 ⊗ d₀` up to terms of positive form degree. -/
structure IsSuperconn (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓛.forgetD) (D : W →ₗ[k] W) : Prop where
  mem : ∀ {i x}, x ∈ 𝓦.gr i → D x ∈ 𝓦.gr (i + 1)
  leibniz : ∀ {i a}, a ∈ 𝓐.gr i → ∀ x, D (a • x) = 𝓐.d a • x + i.negOnePow • a • D x
  p_apply : ∀ x, R.p (D x) = 𝓛.d (R.p x)
  sub_mem : ∀ x, D x - 𝓦.d x ∈ 𝓐.posPart W

section

variable (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓛.forgetD)

namespace IsSuperconn

variable {R} {D : W →ₗ[k] W} (hD : R.IsSuperconn D)

include hD

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The square of `D` is linear over `A`. -/
theorem sq_smul {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (x : W) : D (D (a • x)) = a • D (D x) := by
  rw [hD.leibniz ha, map_add, map_units_smul, hD.leibniz ha, hD.leibniz (𝓐.d_mem ha), 𝓐.d_d,
    zero_smul, zero_add, smul_add, negOnePow_smul_smul,
    negOnePow_congr (a := i + i) (b := 0) (by rw [sub_zero]; exact ⟨i, rfl⟩), Int.negOnePow_succ,
    Int.negOnePow_zero, one_smul, Units.neg_smul]
  abel

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
theorem p_sq (x : W) : R.p (D (D x)) = 0 := by
  rw [hD.p_apply, hD.p_apply, 𝓛.d_d]

omit [IsScalarTower k A W] [IsScalarTower k A M] [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The square of `D` has positive form degree, because `d₀` has square zero. -/
theorem sq_mem_posPart (x : W) : D (D x) ∈ 𝓐.posPart W := by
  have e : D (D x) = (D (D x) - 𝓦.d (D x)) + 𝓦.d (D x - 𝓦.d x) := by
    rw [map_sub, 𝓦.d_d]; abel
  rw [e]
  exact add_mem (hD.sub_mem _) (𝓦.forgetD_d_mem_posPart (hD.sub_mem x))

omit [IsScalarTower k A M] in
/-- On the kernel, `D` is `1 ⊗ d₀` up to elements of the kernel of higher form degree. -/
theorem sub_mem_relFil (h : 𝓐.IsFormAlgebra A₀) {q : ℤ} {x : W} (hx : x ∈ R.relFil q) :
    D x - 𝓦.d x ∈ R.relFil (q + 1) := by
  refine R.relFil_le_of (S := (R.relFil (q + 1)).comap (D - 𝓦.d))
    (fun i j hi a ha v hv hv0 ↦ ?_) hx
  have h1 : D (R.incV v) - 𝓦.d (R.incV v) ∈ R.relFil 1 := by
    refine R.mem_relFil_one h.forgetD (hD.sub_mem _) ?_
    rw [map_sub, hD.p_apply, R.p_d, R.p_incV, hv0, map_zero, map_zero, map_zero, sub_zero]
  rw [Submodule.mem_comap, LinearMap.sub_apply, hD.leibniz ha, 𝓦.forgetD_d_smul ha, add_sub_assoc,
    ← smul_sub, ← smul_sub]
  exact add_mem (R.mem_relFil (by omega) (𝓐.d_mem ha) hv hv0)
    (units_smul_mem _ _ (R.relFil_anti (by omega) (R.smul_mem_relFil ha h1)))

/-- If the square of `D` has form degree at least `q`, then `D` can be changed such that its square
has form degree at least `q + 1`. -/
theorem exists_succ (h : 𝓐.IsFormAlgebra A₀) {q : ℕ} (hq : 1 ≤ q)
    (hDD : ∀ x, D (D x) ∈ R.relFil q) :
    ∃ D' : W →ₗ[k] W, R.IsSuperconn D' ∧ ∀ x, D' (D' x) ∈ R.relFil ((q + 1 : ℕ) : ℤ) := by
  obtain ⟨𝓑, h𝓑⟩ := R.exists_dualBasis h.forgetD
  -- the square of `D` is a cocycle modulo form degree `q + 1`
  have hG : D ∘ₗ D ∈ (homModule 𝓦 (R.kerFil h.forgetD)).gr 2 := by
    refine ⟨fun i x hx ↦ ⟨?_, hD.p_sq x⟩, fun i a ha x ↦ ?_⟩
    · have := hD.mem (hD.mem hx)
      rwa [show i + 1 + 1 = i + 2 by ring] at this
    · rw [negOnePow_congr (b := 0) (by rw [sub_zero]; exact even_two_mul i), Int.negOnePow_zero,
        one_smul]
      exact hD.sq_smul ha x
  have hpos : ∀ x ∈ 𝓐.posPart W, D (D x) ∈ R.relFil ((q + 1 : ℕ) : ℤ) := fun x hx ↦
    Cdga.posPart_le (S := (R.relFil ((q + 1 : ℕ) : ℤ)).comap (D ∘ₗ D)) (fun i hi a ha x ↦ by
      rw [Submodule.mem_comap, LinearMap.comp_apply, hD.sq_smul ha]
      exact R.relFil_anti (by push_cast; omega) (R.smul_mem_relFil ha (hDD x))) hx
  have hdG : ∀ x, (homModule 𝓦 (R.kerFil h.forgetD)).d (D ∘ₗ D) x ∈
      (R.kerFil h.forgetD).fil (q + 1) := fun x ↦ by
    rw [homModule_d_apply 𝓦 _ hG, show (2 : ℤ).negOnePow = 1 from rfl, one_smul]
    change 𝓦.d (D (D x)) - D (D (𝓦.d x)) ∈ R.relFil ((q + 1 : ℕ) : ℤ)
    have e : 𝓦.d (D (D x)) - D (D (𝓦.d x)) =
        D (D (D x - 𝓦.d x)) - (D (D (D x)) - 𝓦.d (D (D x))) := by
      simp only [map_sub]; abel
    rw [e]
    exact _root_.sub_mem (hpos _ (hD.sub_mem x)) (by
      have := hD.sub_mem_relFil h (hDD x)
      rwa [← Nat.cast_succ] at this)
  -- subtract a primitive
  obtain ⟨H, hH, hHq, hH'⟩ := acyclic_homModule h.forgetD.isNonneg 𝓑
    ⟨_, _, h𝓑⟩ (R.acyclic_kerFil h.forgetD) (q := q) hG hDD hdG
  have hHq : ∀ x, H x ∈ R.relFil q := hHq
  have hHs : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, H (a • x) = i.negOnePow • a • H x := fun i a ha x ↦ by
    have := hH.2 i a ha x
    rwa [show (2 - 1) * i = i by ring] at this
  have hHpos : ∀ x ∈ 𝓐.posPart W, H x ∈ R.relFil ((q + 1 : ℕ) : ℤ) := fun x hx ↦
    Cdga.posPart_le (S := (R.relFil ((q + 1 : ℕ) : ℤ)).comap H) (fun i hi a ha x ↦ by
      rw [Submodule.mem_comap, hHs i a ha]
      exact units_smul_mem _ _
        (R.relFil_anti (by push_cast; omega) (R.smul_mem_relFil ha (hHq x)))) hx
  have hle : R.relFil q ≤ 𝓐.posPart W := R.relFil_le_posPart (by exact_mod_cast hq)
  refine ⟨D - H, ⟨fun {i x} hx ↦ ?_, fun {i a} ha x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · exact _root_.sub_mem (hD.mem hx) (hH.1 i x hx).1
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, hD.leibniz ha, hHs i a ha, add_sub_assoc,
      ← smul_sub, ← smul_sub]
  · have : R.p (H x) = 0 := R.relFil_le q (hHq x)
    rw [LinearMap.sub_apply, map_sub, this, sub_zero, hD.p_apply]
  · rw [LinearMap.sub_apply, sub_right_comm]
    exact _root_.sub_mem (hD.sub_mem x) (hle (hHq x))
  · have h1 : D (D x) - (𝓦.d (H x) + H (𝓦.d x)) ∈ R.relFil ((q + 1 : ℕ) : ℤ) := by
      have := hH' x
      rw [LinearMap.sub_apply, homModule_d_apply 𝓦 _ hH, show ((2 : ℤ) - 1).negOnePow = -1 from rfl,
        Units.neg_smul, one_smul, sub_neg_eq_add] at this
      exact this
    have h2 : D (H x) - 𝓦.d (H x) ∈ R.relFil ((q + 1 : ℕ) : ℤ) := by
      have := hD.sub_mem_relFil h (hHq x)
      rwa [← Nat.cast_succ] at this
    have e : (D - H) ((D - H) x) = D (D x) - (𝓦.d (H x) + H (𝓦.d x)) -
        (D (H x) - 𝓦.d (H x)) - H (D x - 𝓦.d x) + H (H x) := by
      simp only [LinearMap.sub_apply, map_sub]; abel
    rw [e]
    exact add_mem (_root_.sub_mem (_root_.sub_mem h1 h2) (hHpos _ (hD.sub_mem x)))
      (hHpos _ (hle (hHq x)))

/-- The operator `D` can be changed to one with square zero. -/
theorem exists_sq_eq_zero (h : 𝓐.IsFormAlgebra A₀) :
    ∃ D' : W →ₗ[k] W, R.IsSuperconn D' ∧ ∀ x, D' (D' x) = 0 := by
  have key : ∀ n : ℕ, ∃ D' : W →ₗ[k] W, R.IsSuperconn D' ∧
      ∀ x, D' (D' x) ∈ R.relFil ((n + 1 : ℕ) : ℤ) := by
    intro n
    induction n with
    | zero =>
      exact ⟨D, hD, fun x ↦ R.mem_relFil_one h.forgetD (hD.sq_mem_posPart x) (hD.p_sq x)⟩
    | succ n ih =>
      obtain ⟨D', hD', hq⟩ := ih
      exact hD'.exists_succ h (by omega) hq
  obtain ⟨K, hK⟩ := R.exists_relFil_eq_bot h.forgetD
  obtain ⟨D', hD', hq⟩ := key K
  refine ⟨D', hD', fun x ↦ ?_⟩
  have := R.relFil_anti (q := K) (by push_cast; omega) (hq x)
  rwa [hK, Submodule.mem_bot] at this

end IsSuperconn

end

section Existence

variable (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓛.forgetD)

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
include R in
/-- An element of `𝓛` of degree `t + 1` has positive form degree. -/
theorem mem_posPart_of_mem_gr {m : M} (hm : m ∈ 𝓛.gr (t + 1)) : m ∈ 𝓐.posPart M := by
  obtain ⟨y, rfl⟩ := R.p_surjective m
  have e : R.p (degCut 𝓦.gr (· = t + 1) y) = R.p y := by
    have := map_degCut_eq (f := R.p.restrictScalars k) (𝒳 := 𝓦.gr) (𝒴 := 𝓛.gr) (m := 0)
      (fun i x hx ↦ by rw [add_zero]; exact R.p_mem i x hx) (t + 1) y
    rw [LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply] at this
    simp only [add_zero] at this
    rw [this, degCut_self hm]
  rw [← e]
  refine R.mem_of_mem_gr (degCut_mem (t + 1) y)
    (S := (𝓐.posPart M).comap (R.p.restrictScalars k)) fun i j hij a ha v hv ↦ ?_
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, p_smul_incV]
  by_cases hj : j = t
  · exact Cdga.smul_mem_posPart (by omega) ha _
  · rw [R.p₀_eq_zero hj hv, map_zero, smul_zero]; exact zero_mem _

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The differential of `𝓛` increases the form degree. -/
theorem d_p_mem_posPart (h : 𝓐.IsFormAlgebra A₀) (x : W) : 𝓛.d (R.p x) ∈ 𝓐.posPart M := by
  refine R.mem_of_smul_incV_mem (S := (𝓐.posPart M).comap (𝓛.d ∘ₗ R.p.restrictScalars k))
    (fun i j a ha v hv ↦ ?_) x
  rw [Submodule.mem_comap, LinearMap.comp_apply, LinearMap.restrictScalars_apply, p_smul_incV,
    𝓛.d_smul ha]
  refine add_mem ?_ (units_smul_mem _ _ (Cdga.posPart_smul_mem h.isNonneg a
    (R.mem_posPart_of_mem_gr (𝓛.d_mem (R.incL_mem _)))))
  by_cases hi : i < 0
  · have : a = 0 := h.eq_zero_of_neg hi ha
    rw [this, map_zero, zero_smul]; exact zero_mem _
  · exact Cdga.smul_mem_posPart (by omega) (𝓐.d_mem ha) _

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- Homogeneous elements of `𝓛` of positive form degree have preimages with these properties. -/
theorem exists_p_eq_of_mem_posPart {n : ℤ} {m : M} (hm : m ∈ 𝓛.gr n) (hm' : m ∈ 𝓐.posPart M) :
    ∃ y ∈ 𝓦.gr n, y ∈ 𝓐.posPart W ∧ R.p y = m := by
  have key : 𝓐.posPart M ≤ (𝓐.posPart W).map (R.p.restrictScalars k) :=
    Cdga.posPart_le fun i hi a ha x ↦ by
      obtain ⟨y, rfl⟩ := R.p_surjective x
      exact ⟨a • y, Cdga.smul_mem_posPart hi ha y, map_smul R.p a y⟩
  obtain ⟨y, hy, rfl⟩ := key hm'
  refine ⟨degCut 𝓦.gr (· = n) y, degCut_mem n y,
    Cdga.degCut_mem_posPart (𝓐 := 𝓐.forgetD) (𝓦 := 𝓦.toGrModule) n hy, ?_⟩
  have := map_degCut_eq (f := R.p.restrictScalars k) (𝒳 := 𝓦.gr) (𝒴 := 𝓛.gr) (m := 0)
    (fun i x hx ↦ by rw [add_zero]; exact R.p_mem i x hx) n y
  simp only [add_zero] at this
  exact this.trans (degCut_self hm)

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- There is an operator with all properties of the differential, except that its square need not be
zero. One differentiates the coordinates with respect to generators of the projective modules, adds
`1 ⊗ d₀`, and corrects the values on the generators such that the projection commutes with the
differentials. -/
theorem exists_isSuperconn (h : 𝓐.IsFormAlgebra A₀) : ∃ D : W →ₗ[k] W, R.IsSuperconn D := by
  obtain ⟨𝓑, -⟩ := R.exists_dualBasis h.forgetD
  -- the operator without the correction
  obtain ⟨D, hD⟩ : ∃ D : W →ₗ[k] W, ∀ x, D x = 𝓑.coordD x + 𝓦.d x := ⟨𝓑.coordD + 𝓦.d, fun _ ↦ rfl⟩
  have hDl : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, D (a • x) = 𝓐.d a • x + i.negOnePow • a • D x :=
    fun i a ha x ↦ by
      rw [hD, hD, 𝓑.coordD_smul ha, 𝓦.forgetD_d_smul ha, smul_add, smul_add, add_assoc]
  have hDm : ∀ i, ∀ x ∈ 𝓦.gr i, D x ∈ 𝓦.gr (i + 1) := fun i x hx ↦ by
    rw [hD]; exact add_mem (𝓑.coordD_mem hx) (𝓦.d_mem hx)
  -- its defect
  obtain ⟨δ, hδ⟩ : ∃ δ : W →ₗ[k] M, ∀ x, δ x = 𝓛.d (R.p x) - R.p (D x) :=
    ⟨𝓛.d ∘ₗ R.p.restrictScalars k - R.p.restrictScalars k ∘ₗ D, fun _ ↦ rfl⟩
  have hδl : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, δ (a • x) = (1 * i).negOnePow • a • δ x := fun i a ha x ↦ by
    have e : R.p (i.negOnePow • a • D x) = i.negOnePow • a • R.p (D x) := by
      rw [← map_smul R.p a]; exact map_units_smul (R.p.restrictScalars k) _ _
    rw [hδ, hδ, hDl i a ha, map_smul, 𝓛.d_smul ha, map_add, map_smul, one_mul, smul_sub, smul_sub,
      e]
    abel
  have hδm : ∀ i, ∀ x ∈ 𝓦.gr i, δ x ∈ 𝓛.gr (i + 1) := fun i x hx ↦ by
    rw [hδ]; exact Submodule.sub_mem _ (𝓛.d_mem (R.p_mem i x hx)) (R.p_mem _ _ (hDm i x hx))
  have hδp : ∀ x, δ x ∈ 𝓐.posPart M := fun x ↦ by
    have : R.p (𝓦.d x) = 0 := R.p_d x
    rw [hδ, hD, map_add, this, add_zero]
    exact Submodule.sub_mem _ (R.d_p_mem_posPart h x)
      (Cdga.map_mem_posPart R.p (𝓑.coordD_mem_posPart h.isNonneg x))
  -- lift the values of the defect on the generators
  choose y hy hyp hyδ using fun i ↦
    R.exists_p_eq_of_mem_posPart (hδm _ _ (𝓑.e_mem i)) (hδp (𝓑.e i))
  obtain ⟨H, hH⟩ : ∃ H : W →ₗ[k] W, H = 𝓑.extend 1 y := ⟨_, rfl⟩
  have hHl : ∀ i, ∀ a ∈ 𝓐.gr i, ∀ x, H (a • x) = i.negOnePow • a • H x := fun i a ha x ↦ by
    rw [hH, 𝓑.extend_smul 1 y ha, one_mul]
  have hHm : ∀ i, ∀ x ∈ 𝓦.gr i, H x ∈ 𝓦.gr (i + 1) := hH ▸ 𝓑.isHomog_extend 𝓦.smul_mem hy
  have hHp : ∀ x, R.p (H x) = δ x := fun x ↦ by
    rw [hH, 𝓑.map_extend, funext hyδ, 𝓑.extend_eq hδl]
  have hHpos : ∀ x, H x ∈ 𝓐.posPart W := fun x ↦ by
    rw [hH, 𝓑.extend_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Cdga.posPart_smul_mem h.isNonneg _ (hyp i)
  refine ⟨D + H, fun {i x} hx ↦ ?_, fun {i a} ha x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact add_mem (hDm i x hx) (hHm i x hx)
  · rw [LinearMap.add_apply, LinearMap.add_apply, hDl i a ha, hHl i a ha, smul_add, smul_add,
      add_assoc]
  · rw [LinearMap.add_apply, map_add, hHp, hδ, add_sub_cancel]
  · rw [LinearMap.add_apply, hD, add_right_comm, add_sub_cancel_right]
    exact add_mem (𝓑.coordD_mem_posPart h.isNonneg x) (hHpos x)

end Existence

end Superconnection

section Split

variable {k A A₀ : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable {V : Type*} [AddCommGroup V] [Module A₀ V]

omit [Algebra k A₀] [IsScalarTower k A₀ A] in
/-- The algebra `A₀` maps to closed elements of the algebra `𝓐` without its differential. -/
theorem _root_.HolFol.Cdga.IsFormAlgebra.isClosedBase_forgetD (h : 𝓐.IsFormAlgebra A₀) :
    𝓐.forgetD.IsClosedBase A₀ := ⟨h.algebraMap_mem, fun _ ↦ rfl⟩

variable (k) [Module k V] [IsScalarTower k A₀ V] in
/-- A complex of modules over `A₀` as a dg module over the algebra `A₀` in degree zero. -/
noncomputable def complexModule (𝓥 : ℤ → Submodule A₀ V) [Decomposition 𝓥] {d₀ : V →ₗ[A₀] V}
    (d₀_mem : ∀ {i v}, v ∈ 𝓥 i → d₀ v ∈ 𝓥 (i + 1)) (d₀_d₀ : ∀ v, d₀ (d₀ v) = 0) :
    DGModule (Cdga.ofComm k A₀) V where
  gr i := (𝓥 i).restrictScalars k
  decomposition :=
    ⟨Decomposition.decompose' (ℳ := 𝓥), Decomposition.left_inv, Decomposition.right_inv⟩
  smul_mem {i j a x} ha hx := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [zero_add]; exact (𝓥 j).smul_mem a hx
    · rw [zero_smul]; exact zero_mem _
  d := d₀.restrictScalars k
  d_mem := d₀_mem
  d_smul {i a} ha x := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl <;> simp [Cdga.ofComm]
  d_d := d₀_d₀

variable [Module k V] [IsScalarTower k A₀ V] (h : 𝓐.IsFormAlgebra A₀) {𝓥 : ℤ → Submodule A₀ V}
variable {L₀ : Type*} [AddCommGroup L₀] [Module A₀ L₀]
variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
variable [Module A₀ L] [IsScalarTower A₀ A L]

/-- **The split resolution.** Let `V → L₀` be a finite resolution by projective modules, and let
`𝓛 = A ⊗ L₀`. Over the algebra `𝓐` without its differential, `A ⊗ V` with the differential `1 ⊗ d₀`
is an adapted resolution of `𝓛` with the differential zero. -/
noncomputable def tensorSplit {t : ℤ} (r : ℕ) [Decomposition 𝓥]
    (h𝓥 : ∀ i : ℤ, i < t - r ∨ t < i → 𝓥 i = ⊥) (hproj : ∀ i, Module.Projective A₀ (𝓥 i))
    {d₀ : V →ₗ[A₀] V} (d₀_mem : ∀ {i v}, v ∈ 𝓥 i → d₀ v ∈ 𝓥 (i + 1)) {p₀ : V →ₗ[A₀] L₀}
    (p₀_eq_zero : ∀ {i v}, i ≠ t → v ∈ 𝓥 i → p₀ v = 0) (p₀_surjective : Function.Surjective p₀)
    (p₀_d₀ : ∀ v, p₀ (d₀ v) = 0) (exact_p₀ : ∀ v ∈ 𝓥 t, p₀ v = 0 → ∃ u ∈ 𝓥 (t - 1), d₀ u = v)
    (d₀_d₀ : ∀ v, d₀ (d₀ v) = 0)
    (exact_d₀ : ∀ i < t, ∀ v ∈ 𝓥 i, d₀ v = 0 → ∃ u ∈ 𝓥 (i - 1), d₀ u = v)
    {𝓛 : DGModule 𝓐 L} {incL : L₀ →ₗ[A₀] L} (incL_mem : ∀ l, incL l ∈ 𝓛.gr t)
    (bijective_incL : Function.Bijective (extMap (A := A) incL)) :
    AdaptedResolution A₀ V L₀ t
      ((complexModule k 𝓥 d₀_mem d₀_d₀).dolbeault h.isClosedBase_forgetD) 𝓛.forgetD where
  r := r
  gr := 𝓥
  gr_eq_bot := h𝓥
  projective := hproj
  incV := TensorProduct.mk A₀ A V 1
  incV_mem {i v} hv := by
    rw [← zero_add i]
    exact DGModule.tmul_mem_dolbeault _ _ SetLike.GradedOne.one_mem hv
  bijective_incV := by
    have : extMap (A := A) (TensorProduct.mk A₀ A V 1) = LinearMap.id :=
      TensorProduct.ext' fun a v ↦ by
        rw [extMap_tmul, TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          LinearMap.id_apply]
    rw [this]
    exact Function.bijective_id
  incL := incL
  incL_mem := incL_mem
  bijective_incL := bijective_incL
  d₀ := d₀
  d₀_mem := d₀_mem
  d_incV v := by
    rw [TensorProduct.mk_apply, DGModule.dolbeault_d_tmul _ _ SetLike.GradedOne.one_mem,
      LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add, Int.negOnePow_zero, one_smul]
    exact (sub_self ((1 : A) ⊗ₜ[A₀] d₀ v)).symm ▸ zero_mem _
  p₀ := p₀
  p₀_eq_zero := p₀_eq_zero
  p₀_surjective := p₀_surjective
  p₀_d₀ := p₀_d₀
  exact_p₀ := exact_p₀
  d₀_d₀ := d₀_d₀
  exact_d₀ := exact_d₀
  p := extMapA (incL ∘ₗ p₀)
  p_incV v := one_smul A _
  p_d x := by
    rw [LinearMap.zero_apply]
    induction x using dolbeault_induction 𝓐.forgetD with
    | zero => rw [map_zero, map_zero]
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul i a ha v =>
      rw [DGModule.dolbeault_d_tmul _ _ ha, LinearMap.zero_apply, TensorProduct.zero_tmul, zero_add,
        ← ParamExt.units_smul_tmul]
      change (i.negOnePow • a) • incL (p₀ (d₀ v)) = 0
      rw [p₀_d₀, map_zero, smul_zero]

end Split

end AdaptedResolution

variable {k A A₀ : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable {L : Type*} [AddCommGroup L] [Module k L] [Module A L] [IsScalarTower k A L]
variable [Module A₀ L] [IsScalarTower A₀ A L]
variable {V L₀ : Type*} [AddCommGroup V] [Module A₀ V] [AddCommGroup L₀] [Module A₀ L₀]

/-- **Existence of adapted resolutions** (the algebraic part of Theorem `thm:adapted-resolution`).
Let `𝓛` be a dg module over an algebra of forms `𝓐` which is the extension `A ⊗ L₀` of a module `L₀`
over `A₀` in degree `t`, and let `0 → V ^ (t-r) → ⋯ → V ^ t → L₀ → 0` be an exact complex of modules
over `A₀`, where the modules `V ^ i` are projective. Then there are a differential on `A ⊗ V` and an
adapted resolution `A ⊗ V → 𝓛` with this complex as its part of form degree zero. This map is
surjective and a quasi-isomorphism, by `HolFol.AdaptedResolution.p_surjective` and
`HolFol.AdaptedResolution.isQuasiIso`. -/
theorem exists_adaptedResolution (h : 𝓐.IsFormAlgebra A₀) {t : ℤ} (r : ℕ)
    (𝓥 : ℤ → Submodule A₀ V) [Decomposition 𝓥] (h𝓥 : ∀ i : ℤ, i < t - r ∨ t < i → 𝓥 i = ⊥)
    (hproj : ∀ i, Module.Projective A₀ (𝓥 i)) {d₀ : V →ₗ[A₀] V}
    (d₀_mem : ∀ {i v}, v ∈ 𝓥 i → d₀ v ∈ 𝓥 (i + 1)) {p₀ : V →ₗ[A₀] L₀}
    (p₀_eq_zero : ∀ {i v}, i ≠ t → v ∈ 𝓥 i → p₀ v = 0) (p₀_surjective : Function.Surjective p₀)
    (p₀_d₀ : ∀ v, p₀ (d₀ v) = 0) (exact_p₀ : ∀ v ∈ 𝓥 t, p₀ v = 0 → ∃ u ∈ 𝓥 (t - 1), d₀ u = v)
    (d₀_d₀ : ∀ v, d₀ (d₀ v) = 0)
    (exact_d₀ : ∀ i < t, ∀ v ∈ 𝓥 i, d₀ v = 0 → ∃ u ∈ 𝓥 (i - 1), d₀ u = v)
    {𝓛 : DGModule 𝓐 L} {incL : L₀ →ₗ[A₀] L} (incL_mem : ∀ l, incL l ∈ 𝓛.gr t)
    (bijective_incL : Function.Bijective (extMap (A := A) incL)) :
    ∃ (𝓔 : DGModule 𝓐 (A ⊗[A₀] V)) (R : AdaptedResolution A₀ V L₀ t 𝓔 𝓛),
      R.r = r ∧ R.gr = 𝓥 ∧ R.d₀ = d₀ ∧ R.p₀ = p₀ ∧ R.incL = incL ∧ ∀ v, R.incV v = 1 ⊗ₜ v := by
  let _ : Module k V := Module.compHom V (algebraMap k A₀)
  have : IsScalarTower k A₀ V := ⟨fun c r v ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  -- the resolution over the algebra without its differential
  let R₀ := AdaptedResolution.tensorSplit h (𝓛 := 𝓛) r h𝓥 hproj d₀_mem p₀_eq_zero p₀_surjective
    p₀_d₀ exact_p₀ d₀_d₀ exact_d₀ incL_mem bijective_incL
  obtain ⟨D₁, hD₁⟩ := R₀.exists_isSuperconn h
  obtain ⟨D, hD, hDD⟩ := hD₁.exists_sq_eq_zero h
  let 𝓦 := (AdaptedResolution.complexModule k 𝓥 d₀_mem d₀_d₀).dolbeault h.isClosedBase_forgetD
  let 𝓔 : DGModule 𝓐 (A ⊗[A₀] V) :=
    { gr := 𝓦.gr
      smul_mem := 𝓦.smul_mem
      d := D
      d_mem := hD.mem
      d_smul := hD.leibniz
      d_d := hDD }
  refine ⟨𝓔, { R₀ with
    incV_mem := R₀.incV_mem
    incL_mem := incL_mem
    d_incV := fun v ↦ ?_
    p_d := hD.p_apply }, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  have := add_mem (hD.sub_mem (R₀.incV v)) (R₀.d_incV v)
  rwa [sub_add_sub_cancel] at this

end HolFol
