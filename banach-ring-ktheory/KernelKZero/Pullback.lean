module

public import KernelKZero.ConstantFamilies
public import KernelKZero.FlatCover
public import KernelKZero.Homotopy

/-!
# The pullback of a family of kernels

Let `φ` be a smooth function on `B' ⧸ Γ'` with values in `B`, where `B` and `B'` have finite
dimension. A family `K(x, u, v)` of kernels over `B ⧸ Γ` has the pullback `K([φ(x)], u, v)`, which
is a family over `B' ⧸ Γ'` (`pullback`). This is a homomorphism of algebras. If `[φ(x)] ∈ C` for all
`x ∈ C'`, then the pullback of a family which is flat on `C` is flat on `C'`. So there is an induced
homomorphism `𝓓_C → 𝓓_C'` (`KernelQuotient.pullback`).

For the circle, consider the functions `φ_t(x) = a + t g(x)` with a real parameter `t` and a smooth
function `g`. For a fixed family the values of the pullback by `φ_t` depend continuously on `t`,
uniformly in `x`, `u` and `v` (`eventually_norm_pullback_sub_le`). All pullbacks vanish outside the
same square. Hence matrices of the form `(φ_t^* T - φ_s^* T) (c + V)` are quasi-regular if `t` is
close to `s` (`eventually_isQuasiregular_pullback`). This is the assumption in
`scalarRelMap_eq_of_isQuasiregular`.
-/

@[expose] public section

open Filter HUnital KernelJets MeasureTheory Set SmoothKernels Topology
open scoped ContDiff

namespace KernelKZero

section Pullback

variable {B B' : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup B']
  [NormedSpace ℝ B'] {Γ : AddSubgroup B} {Γ' : AddSubgroup B'}

/-- The pullback `K([φ(x)], u, v)` of a family of kernels `K(x, u, v)` under a smooth function `φ`,
as a homomorphism of algebras. -/
def pullback (φ : B' ⧸ Γ' → B) (hφ : ContDiff ℝ ∞ fun b : B' ↦ φ b) :
    kernelFamilies Γ →ₙₐ[ℂ] kernelFamilies Γ' where
  toFun K := ⟨fun p ↦ K.1 (φ p.1, p.2), K.2.1.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd),
    K.2.2.imp fun _ hR _ u v h ↦ hR _ u v h⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem pullback_apply (φ : B' ⧸ Γ' → B) (hφ : ContDiff ℝ ∞ fun b : B' ↦ φ b)
    (K : kernelFamilies Γ) (x : B' ⧸ Γ') (z : ℝ × ℝ) :
    (pullback φ hφ K).1 (x, z) = K.1 (φ x, z) := rfl

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ B'] {C : Set (B ⧸ Γ)} {C' : Set (B' ⧸ Γ')}

theorem pullback_mem_flatKernels {φ : B' ⧸ Γ' → B} (hφ : ContDiff ℝ ∞ fun b : B' ↦ φ b)
    (h : ∀ x ∈ C', (φ x : B ⧸ Γ) ∈ C) {K : kernelFamilies Γ} (hK : K ∈ flatKernels Γ C) :
    pullback φ hφ K ∈ flatKernels Γ' C' :=
  (isFlatOn_comp (mem_flatKernels.1 hK) K.2.1 (h := fun p : B' × ℝ × ℝ ↦ (φ p.1, p.2))
    ((hφ.comp contDiff_fst).prodMk contDiff_snd)).mono fun _ hp ↦ ⟨h _ hp.1, mem_univ _⟩

/-- If `[φ(x)] ∈ C` for all `x ∈ C'`, then the pullback under `φ` defines a homomorphism
`𝓓_C → 𝓓_C'`. -/
noncomputable def KernelQuotient.pullback (φ : B' ⧸ Γ' → B) (hφ : ContDiff ℝ ∞ fun b : B' ↦ φ b)
    (h : ∀ x ∈ C', (φ x : B ⧸ Γ) ∈ C) : KernelQuotient Γ C →ₙₐ[ℂ] KernelQuotient Γ' C' :=
  quotientLift _ ((quotientMk _).comp (KernelKZero.pullback φ hφ)) fun _ hK ↦
    (Submodule.Quotient.mk_eq_zero _).2 (pullback_mem_flatKernels hφ h hK)

theorem KernelQuotient.pullback_mk (φ : B' ⧸ Γ' → B) (hφ : ContDiff ℝ ∞ fun b : B' ↦ φ b)
    (h : ∀ x ∈ C', (φ x : B ⧸ Γ) ∈ C) (K : kernelFamilies Γ) :
    KernelQuotient.pullback φ hφ h (Submodule.Quotient.mk K) =
      Submodule.Quotient.mk (KernelKZero.pullback φ hφ K) := rfl

end Pullback

section Norm

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {Γ : AddSubgroup B}

/-- A bound for the product of two families of kernels. -/
theorem norm_mul_apply_le {K L : kernelFamilies Γ} {R ε M : ℝ} (hR : 0 ≤ R)
    (hKR : ∀ x u v, R < |u| ∨ R < |v| → K.1 (x, u, v) = 0) (hK : ∀ p, ‖K.1 p‖ ≤ ε)
    (hL : ∀ p, ‖L.1 p‖ ≤ M) (p : (B ⧸ Γ) × ℝ × ℝ) : ‖(K * L).1 p‖ ≤ 2 * R * (ε * M) := by
  obtain ⟨x, u, v⟩ := p
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hK (x, u, v))
  rw [kernelFamilies.mul_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-R) R)
    fun w hw ↦ by rw [hKR x u w (.inr (not_le.1 fun h ↦ hw (abs_le.1 h))), zero_mul]]
  refine (norm_setIntegral_le_of_norm_le_const (C := ε * M) measure_Icc_lt_top
    fun w _ ↦ ?_).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul (hK _) (hL _) (norm_nonneg _) hε
  · rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring

/-- Over a compact base, finitely many families of kernels vanish outside one square in the
variables `u` and `v`, and they have a common bound. -/
theorem exists_common_bound [CompactSpace (B ⧸ Γ)] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) (kernelFamilies Γ)) : ∃ R : ℝ, 0 ≤ R ∧
      (∀ k l x u v, R < |u| ∨ R < |v| → (T k l).1 (x, u, v) = 0) ∧ ∀ k l p, ‖(T k l).1 p‖ ≤ R := by
  have h (q : Fin n × Fin n) : ∃ R : ℝ, 0 ≤ R ∧
      (∀ x u v, R < |u| ∨ R < |v| → (T q.1 q.2).1 (x, u, v) = 0) ∧
      ∀ p, ‖(T q.1 q.2).1 p‖ ≤ R := by
    obtain ⟨R, hR⟩ := (T q.1 q.2).2.2
    have hc : Continuous (T q.1 q.2).1 := by
      have h₁ : IsOpenQuotientMap fun p : B × ℝ × ℝ ↦ ((p.1 : B ⧸ Γ), p.2) :=
        QuotientAddGroup.isOpenQuotientMap_mk.prodMap .id
      exact h₁.isQuotientMap.continuous_iff.2 (T q.1 q.2).2.1.continuous
    obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support
      (mem_kernelFamilies_iff_hasCompactSupport.1 (T q.1 q.2).2).2
    refine ⟨max 0 (max R M), le_max_left _ _, fun x u v h ↦ hR x u v ?_, fun p ↦ ?_⟩
    · have h₁ : R ≤ max 0 (max R M) := (le_max_left _ _).trans (le_max_right _ _)
      exact h.imp h₁.trans_lt h₁.trans_lt
    · exact (hM p).trans ((le_max_right _ _).trans (le_max_right _ _))
  choose R hR₀ hR hRb using h
  obtain ⟨S, hS⟩ := Finite.exists_le R
  refine ⟨max 0 S, le_max_left _ _, fun k l x u v h ↦ hR (k, l) x u v ?_, fun k l p ↦ ?_⟩
  · have h₁ : R (k, l) ≤ max 0 S := (hS _).trans (le_max_right _ _)
    exact h.imp h₁.trans_lt h₁.trans_lt
  · exact (hRb (k, l) p).trans ((hS _).trans (le_max_right _ _))

end Norm

section Circle

variable {T : ℝ} [hT : Fact (0 < T)] {g : AddCircle T → ℝ}

omit hT in
theorem contDiff_line {g : AddCircle T → ℝ} (hg : ContDiff ℝ ∞ fun x : ℝ ↦ g x) (a t : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ ↦ a + t * g x :=
  contDiff_const.add (contDiff_const.mul hg)

/-- For a fixed family of kernels, the values of its pullback under `a + t g` depend continuously on
`t`, uniformly in `x`, `u` and `v`. -/
theorem eventually_norm_pullback_sub_le (hg : ContDiff ℝ ∞ fun x : ℝ ↦ g x) (a s : ℝ) {ε : ℝ}
    (hε : 0 < ε) (K : kernelFamilies (AddSubgroup.zmultiples T)) : ∀ᶠ t in 𝓝 s, ∀ p,
      ‖(pullback (fun x ↦ a + t * g x) (contDiff_line hg a t) K -
        pullback (fun x ↦ a + s * g x) (contDiff_line hg a s) K :
          kernelFamilies (AddSubgroup.zmultiples T)).1 p‖ ≤ ε := by
  -- the family is uniformly continuous, because its support is compact
  have hKc : Continuous K.1 := by
    have h₁ : IsOpenQuotientMap fun p : ℝ × ℝ × ℝ ↦ ((p.1 : AddCircle T), p.2) :=
      QuotientAddGroup.isOpenQuotientMap_mk.prodMap .id
    exact h₁.isQuotientMap.continuous_iff.2 K.2.1.continuous
  have hK : UniformContinuous K.1 :=
    HasCompactSupport.uniformContinuous_of_continuous (mem_kernelFamilies_addCircle.1 K.2).2 hKc
  obtain ⟨δ, hδ, hKδ⟩ := Metric.uniformContinuous_iff.1 hK ε hε
  -- the function `g` is bounded
  have hgc : Continuous g :=
    (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples T)).continuous_iff.2 hg.continuous
  obtain ⟨M, hM⟩ := (isCompact_univ (X := AddCircle T)).exists_bound_of_continuousOn
    hgc.continuousOn
  have h₂ : ∀ᶠ t in 𝓝 s, |t - s| * (|M| + 1) < δ := by
    have h₃ : Tendsto (fun t ↦ |t - s| * (|M| + 1)) (𝓝 s) (𝓝 (|s - s| * (|M| + 1))) :=
      (((continuous_id.sub continuous_const).abs).mul continuous_const).tendsto s
    rw [sub_self, abs_zero, zero_mul] at h₃
    exact h₃.eventually_lt_const hδ
  filter_upwards [h₂] with t ht
  rintro ⟨x, z⟩
  have h₄ : dist ((((a + t * g x : ℝ) : AddCircle T), z) : AddCircle T × ℝ × ℝ)
      (((a + s * g x : ℝ) : AddCircle T), z) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, ← AddCircle.coe_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt (lt_of_le_of_lt ?_ ht)
    have h₅ : a + t * g x - (a + s * g x) = (t - s) * g x := by ring
    rw [h₅, Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    exact ((hM x (mem_univ x)).trans (le_abs_self M)).trans (le_add_of_nonneg_right zero_le_one)
  have h₆ := (hKδ h₄).le
  rwa [dist_eq_norm] at h₆

/-- For matrices `X`, `V` of families of kernels over the circle and a complex matrix `c`, the
matrix `(φ_t^* X - φ_s^* X) (c + V)` is quasi-regular if `t` is close to `s`. Here `φ_t = a + t g`.
-/
theorem eventually_isQuasiregular_pullback (hg : ContDiff ℝ ∞ fun x : ℝ ↦ g x) (a s : ℝ) {n : ℕ}
    (X V : Matrix (Fin n) (Fin n) (kernelFamilies (AddSubgroup.zmultiples T)))
    (c : Matrix (Fin n) (Fin n) ℂ) : ∀ᶠ t in 𝓝 s, IsQuasiregular
      (mulScalarAdd (X.map (pullback (fun x ↦ a + t * g x) (contDiff_line hg a t)) -
        X.map (pullback (fun x ↦ a + s * g x) (contDiff_line hg a s))) V c) := by
  have : CompactSpace (ℝ ⧸ AddSubgroup.zmultiples T) :=
    inferInstanceAs (CompactSpace (AddCircle T))
  obtain ⟨R₁, hR₁, hX, -⟩ := exists_common_bound X
  obtain ⟨R₂, hR₂, hV, hVb⟩ := exists_common_bound V
  obtain ⟨M, hM⟩ := Finite.exists_le fun q : Fin n × Fin n ↦ ‖c q.1 q.2‖
  let R : ℝ := max R₁ R₂
  have hR : 0 ≤ R := hR₁.trans (le_max_left _ _)
  obtain ⟨δ, hδ, hS⟩ := isQuasiregular_kernelFamilies n R
  let N : ℝ := n * (2 * R * R₂ + |M|)
  have hN : 0 ≤ N := by positivity
  let ε : ℝ := δ / (N + 1)
  have hε : 0 < ε := by positivity
  have h₁ : ∀ᶠ t in 𝓝 s, ∀ (q : Fin n × Fin n) p,
      ‖(pullback (fun x ↦ a + t * g x) (contDiff_line hg a t) (X q.1 q.2) -
        pullback (fun x ↦ a + s * g x) (contDiff_line hg a s) (X q.1 q.2) :
          kernelFamilies (AddSubgroup.zmultiples T)).1 p‖ ≤ ε :=
    eventually_all.2 fun q ↦ eventually_norm_pullback_sub_le hg a s hε (X q.1 q.2)
  filter_upwards [h₁] with t ht
  let Y : Matrix (Fin n) (Fin n) (kernelFamilies (AddSubgroup.zmultiples T)) :=
    X.map (pullback (fun x ↦ a + t * g x) (contDiff_line hg a t)) -
      X.map (pullback (fun x ↦ a + s * g x) (contDiff_line hg a s))
  have hYε (k l : Fin n) (p) : ‖(Y k l).1 p‖ ≤ ε := ht (k, l) p
  have hYR (k l : Fin n) (x u v) (h : R < |u| ∨ R < |v|) : (Y k l).1 (x, u, v) = 0 := by
    have h₂ : R₁ < |u| ∨ R₁ < |v| := h.imp (le_max_left _ _).trans_lt (le_max_left _ _).trans_lt
    exact (congrArg₂ (· - ·) (hX k l _ u v h₂) (hX k l _ u v h₂)).trans (sub_zero _)
  have hVR (k l : Fin n) (x u v) (h : R < |u| ∨ R < |v|) : (V k l).1 (x, u, v) = 0 :=
    hV k l x u v (h.imp (le_max_right _ _).trans_lt (le_max_right _ _).trans_lt)
  have hentry (k j : Fin n) (p) : (mulScalarAdd Y V c k j).1 p =
      ∑ l, ((Y k l * V l j).1 p + c l j * (Y k l).1 p) := by
    have h₂ : mulScalarAdd Y V c k j = ∑ l, (Y k l * V l j + c l j • Y k l) := by
      rw [mulScalarAdd, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
        Finset.sum_add_distrib]
    rw [h₂, kernelFamilies_sum_apply]
    rfl
  refine hS _ (fun k j x u v h ↦ ?_) fun k j p ↦ ?_
  · rw [hentry]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have h₂ : (Y k l * V l j).1 (x, u, v) = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun w ↦ ?_)
      change (Y k l).1 (x, u, w) * (V l j).1 (x, w, v) = 0
      rcases h with h | h
      · rw [hYR k l x u w (.inl h), zero_mul]
      · rw [hVR l j x w v (.inr h), mul_zero]
    rw [h₂, hYR k l x u v h, mul_zero, add_zero]
  · rw [hentry]
    have h₂ (l : Fin n) : ‖(Y k l * V l j).1 p + c l j * (Y k l).1 p‖ ≤
        (2 * R * R₂ + |M|) * ε := by
      refine (norm_add_le _ _).trans ?_
      have h₃ := norm_mul_apply_le hR (hYR k l) (hYε k l) (hVb l j) p
      have h₄ : ‖c l j * (Y k l).1 p‖ ≤ |M| * ε := by
        rw [norm_mul]
        exact mul_le_mul ((hM (l, j)).trans (le_abs_self M)) (hYε k l p) (norm_nonneg _)
          (abs_nonneg _)
      linarith
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ h₂ l).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    change N * (δ / (N + 1)) ≤ δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

end Circle

end KernelKZero
