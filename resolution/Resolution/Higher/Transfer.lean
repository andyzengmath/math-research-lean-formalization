module

public import HolFol.Transfer
public import Resolution.Higher.Weights

/-!
# Transfer of `L∞`-structures with weights

Let the ground ring contain `ℚ`, and let the dg algebra of the coefficients be zero in negative
degrees. Let `p` be a surjective chain map from a complex of projective modules in a bounded range
of negative degrees to an `L∞`-algebroid, with acyclic kernel. The transfer theorem gives a
structure of an `L∞`-algebroid on the complex for which `p` is a strict morphism. If all data have
compatible weights, then the structure can be chosen such that all its brackets have the weight
zero. The construction proceeds by the number of inputs, and in each step the brackets are replaced
by their components of weight zero. These components satisfy the same linear equations.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym

namespace Resolution

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
  {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
  {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  {𝒜 : ℤ → Submodule k A} [Decomposition 𝒜] {𝒰 : ℤ → Submodule k W} [Decomposition 𝒰]
  {𝓦 : DGModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {ℓ : LInfAlgebroid 𝓜} {p : W →ₗ[A] M}
  {hp : ∀ i, ∀ x ∈ 𝓦.gr i, p.restrictScalars k x ∈ 𝓜.gr i}

variable (𝒜 𝒰 𝓦 ℓ p hp) in
/-- The weights `𝒜` of the coefficients and `𝒰` of the module are compatible with the degrees, with
the module structure, with the differential, with the kernel of `p`, and with the brackets and the
anchors of the target, which has no weights of its own. -/
structure IsWeighted : Prop where
  compatible : Compatible 𝓦.gr 𝒰
  compatible_coeff : Compatible 𝓐.gr 𝒜
  smul_mem : ∀ {d e a x}, a ∈ 𝒜 d → x ∈ 𝒰 e → a • x ∈ 𝒰 (d + e)
  d_mem : ∀ {d x}, x ∈ 𝒰 d → 𝓦.d x ∈ 𝒰 d
  /-- The kernel of `p` is a graded submodule. -/
  ker : ∀ x, p x = 0 → ∀ d, p (decompose 𝒰 x d : W) = 0
  /-- The brackets of the images of elements of given weights are the images of elements whose
  weight is the sum of these weights. -/
  q_mem : ∀ D, ∀ c ∈ wordWeight 𝓦.gr 𝒰 D,
    ∃ y ∈ 𝒰 D, p y = ℓ.q (GSym.map (p.restrictScalars k) hp c)
  /-- The anchors of the images of elements of given weights raise the weight of a coefficient by
  the sum of these weights. -/
  Q_mem : ∀ {d a}, a ∈ 𝒜 d → ∀ D, ∀ c ∈ wordWeight 𝓦.gr 𝒰 D,
    ℓ.Q a (GSym.map (p.restrictScalars k) hp c) ∈ 𝒜 (d + D)

theorem IsWeighted.decompose_smul (hw : IsWeighted 𝒜 𝒰 𝓦 ℓ p hp) {d : ℤ} {a : A} (ha : a ∈ 𝒜 d)
    (x : W) (e : ℤ) :
    (decompose 𝒰 (a • x) (d + e) : W) = a • (decompose 𝒰 x e : W) := by
  induction x using Decomposition.inductionOn 𝒰 with
  | zero => simp
  | @homogeneous e' x =>
    have hx := hw.smul_mem ha x.2
    by_cases h : e' = e
    · subst h
      rw [decompose_of_mem_same _ hx, decompose_of_mem_same _ x.2]
    · rw [decompose_of_mem_ne _ hx (by omega), decompose_of_mem_ne _ x.2 h, smul_zero]
  | add x y hx hy =>
    simp only [smul_add, decompose_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]

/-- Let `p` be a strict morphism from `s` to `ℓ`. If the brackets of `s` are replaced by their
components of weight zero and the anchors are kept, then `p` remains a strict morphism. -/
theorem IsWeighted.exists_weightZero (hw : IsWeighted 𝒜 𝒰 𝓦 ℓ p hp)
    {s : PreLInfAlgebroid 𝓦.toGrModule} (hs : IsStrictHom s ℓ.toPreLInfAlgebroid p) :
    ∃ t : PreLInfAlgebroid 𝓦.toGrModule, t.q = weightZero hw.compatible s.q ∧
      IsStrictHom t ℓ.toPreLInfAlgebroid p := by
  have hQ : s.Q = ℓ.pullQ p hp := LinearMap.ext fun a ↦ LinearMap.ext fun c ↦ hs.map_Q a c
  have hpq : ∀ c, p (weightZero hw.compatible s.q c) =
      ℓ.q (GSym.map (p.restrictScalars k) hp c) := by
    refine LinearMap.congr_fun (f := p.restrictScalars k ∘ₗ weightZero hw.compatible s.q)
      (g := ℓ.q ∘ₗ (GSym.map (p.restrictScalars k) hp).toLinearMap)
      (hom_ext_wordWeight hw.compatible fun D c hc ↦ ?_)
    obtain ⟨y, hy, e⟩ := hw.q_mem D c hc
    have zero : p (s.q c - y) = 0 := by rw [map_sub, hs.map_q, e, sub_self]
    have := hw.ker _ zero D
    rw [decompose_sub, DirectSum.sub_apply, AddSubgroupClass.coe_sub, map_sub,
      decompose_of_mem_same _ hy, sub_eq_zero, ← weightZero_apply hw.compatible hc] at this
    exact this.trans e
  obtain ⟨t, htq, htQ⟩ := ℓ.exists_of_pullQ p hp
    (isHomog_weightZero hw.compatible s.isHomog_q)
    (by rw [weightZero_apply hw.compatible one_mem_wordWeight, s.q_one]; simp) hpq
    fun {i l a x} ha hx c ↦ by
      rw [← hQ]
      -- reduce to homogeneous `a` and `x` and to words of given weight
      induction ha using hw.compatible_coeff.induction with
      | zero => simp
      | add a b _ _ h h' =>
        simp only [add_smul, map_add, add_mul, LinearMap.add_apply, smul_add, h, h']
        abel
      | homogeneous d a ha had =>
        induction hx using hw.compatible.induction with
        | zero => simp
        | add x y _ _ h h' => simp only [smul_add, map_add, add_mul, h, h']; abel
        | homogeneous e x hx hxe =>
          let _ := wordDecomposition hw.compatible
          induction c using Decomposition.inductionOn (wordWeight 𝓦.gr 𝒰) with
          | zero => simp
          | add c c' h h' => simp only [mul_add, map_add, smul_add, add_smul, h, h']; abel
          | @homogeneous D c =>
            have hQa : s.Q a (sg (GSym.gr 𝓦.gr) l (c : GSym 𝓦.gr)) ∈ 𝒜 (d + D) := by
              rw [hs.map_Q]
              exact hw.Q_mem had D _ (sg_mem_wordWeight l c.2)
            rw [weightZero_apply hw.compatible
                (ι_mul_mem_wordWeight_of_mem (𝓦.smul_mem ha hx) (hw.smul_mem had hxe) c.2),
              weightZero_apply hw.compatible (ι_mul_mem_wordWeight_of_mem hx hxe c.2),
              s.leibniz ha hx, decompose_add, DirectSum.add_apply, Submodule.coe_add,
              add_assoc d e D, ← hw.decompose_smul had, show d + (e + D) = d + D + e by ring,
              decompose_of_mem_same _ (hw.smul_mem hQa hxe)]
            congr 1
            rw [← degCut_eq, ← degCut_eq, map_units_smul]
  exact ⟨t, htq, hp, fun c ↦ by rw [htq]; exact hpq c, fun a c ↦ by rw [htQ]; rfl⟩

omit [Decomposition 𝒰] in
/-- Let `p` be a strict morphism with acyclic kernel from `s` to an `L∞`-algebroid. If the unary
bracket of `s` is the differential, then `s` satisfies the hypotheses of the correction of the
higher Jacobi identities. -/
theorem correctable_of_isStrictHom {s : PreLInfAlgebroid 𝓦.toGrModule}
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) (hsp : IsStrictHom s ℓ.toPreLInfAlgebroid p)
    {𝓝 : FilModule 𝓐 W} (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) : s.Correctable 𝓝 := by
  have hι : ∀ {i x}, x ∈ 𝓝.gr i → ∀ c,
      GSym.map (p.restrictScalars k) hsp.map_mem (ι 𝓦.gr x * c) = 0 := fun {i x} hx c ↦ by
    rw [map_mul, map_ι, LinearMap.coe_restrictScalars, (h𝓝.mem_gr.1 hx).2, map_zero, zero_mul]
  exact
    { q_ι := hs
      d_eq := h𝓝.d_eq
      gr_le := fun m x hx ↦ (h𝓝.mem_gr.1 hx).1
      q_mem := fun {i j x c} hx hc ↦ h𝓝.mem_gr.2
        ⟨s.isHomog_q _ _ (ι_mul_mem_gr (h𝓝.mem_gr.1 hx).1 hc), by rw [hsp.map_q, hι hx, map_zero]⟩
      Q_eq_zero := fun hx a c ↦ by rw [hsp.map_Q, hι hx, map_zero]
      jacobiator_mem := fun i c hc ↦ h𝓝.mem_gr.2
        ⟨(s.isHomog_q.comp (isHomog_coder s.isHomog_q)) i c hc, by
          rw [LinearMap.comp_apply, hsp.map_q, map_coder _ hsp.map_mem hsp.map_q, ℓ.jacobi]⟩ }

/-- One step of the construction. Let `s` have the given differential and brackets of weight zero,
let `p` be a strict morphism from `s` to `ℓ`, and let the Jacobi identities of `s` with at most `n`
inputs hold, where `1 ≤ n`. Then there are data `t` with the same properties whose Jacobi identities
with at most `n + 1` inputs hold. -/
theorem IsWeighted.exists_step (hw : IsWeighted 𝒜 𝒰 𝓦 ℓ p hp) [Algebra ℚ k] (h𝓐 : 𝓐.IsNonneg)
    (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove) {𝓝 : FilModule 𝓐 W}
    (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) {s : PreLInfAlgebroid 𝓦.toGrModule}
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) (hsp : IsStrictHom s ℓ.toPreLInfAlgebroid p)
    (hsw : HasWeight 𝓦.gr 𝒰 𝒰 0 s.q) {n : ℕ} (hn : 1 ≤ n) (hJ : s.JacobiLE n) :
    ∃ t : PreLInfAlgebroid 𝓦.toGrModule, (∀ x, t.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom t ℓ.toPreLInfAlgebroid p ∧ HasWeight 𝓦.gr 𝒰 𝒰 0 t.q ∧ t.JacobiLE (n + 1) := by
  obtain ⟨K, hK⟩ := h𝓝.finite
  obtain ⟨u, hu, huJ, huQ, huV, huN⟩ := PreLInfAlgebroid.exists_correction_step h𝓐 𝓑 h𝓑
    h𝓝.acyclic hK
    (correctable_of_isStrictHom hs hsp h𝓝) hn hJ
  have hup : IsStrictHom u ℓ.toPreLInfAlgebroid p := by
    refine ⟨hsp.map_mem, ?_, fun a c ↦ by rw [huQ, hsp.map_Q]⟩
    have h0 : p.restrictScalars k ∘ₗ (u.q - s.q) = 0 :=
      hom_ext_of_mem (𝒲 := GSym.gr 𝓦.gr) fun i c hc ↦ (h𝓝.mem_gr.1 (huN i c hc)).2
    intro c
    have h := LinearMap.congr_fun h0 c
    rw [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply, sub_eq_zero] at h
    exact h.trans (hsp.map_q c)
  obtain ⟨t, htq, htp⟩ := hw.exists_weightZero hup
  let h := hw.compatible
  let τ := u.q - s.q
  have huτ : u.q = s.q + τ := (add_sub_cancel _ _).symm
  have htτ : t.q = s.q + weightZero h τ := by
    rw [htq, huτ, weightZero_add, weightZero_eq_self h hsw]
  have hτ : VanishLE n (weightZero h τ) := vanishLE_weightZero h huV
  refine ⟨t, fun x ↦ ?_, htp, by rw [htq]; exact hasWeight_weightZero h, fun r hr c hc ↦ ?_⟩
  · rw [htτ, LinearMap.add_apply, hs, hτ 1 hn _ (PreLInfAlgebroid.ι_mem_ar_one x), add_zero]
  · -- the Jacobi identity of `u`, projected to the weight of the word
    have key : (⨆ D, wordWeight 𝓦.gr 𝒰 D ⊓ ar 𝓦.gr r) ≤
        LinearMap.ker (t.q ∘ₗ GSym.coder t.q) := by
      refine iSup_le fun D b hb ↦ ?_
      have hδ : HasWeight 𝓦.gr 𝒰 𝒰 0 (𝓦.d ∘ₗ letter 𝓦.gr) := fun D c hc ↦ by
        rw [add_zero]
        exact hw.d_mem (letter_mem_of_mem_wordWeight hc)
      have hδ' : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 (𝓦.d ∘ₗ letter 𝓦.gr) := fun i c hc ↦ by
        have := isHomog_letter i c hc
        rw [add_zero] at this
        exact 𝓦.d_mem this
      have hder : der 𝓦.d b ∈ wordWeight 𝓦.gr 𝒰 D := by
        have := hδ.coder h hδ' D b hb.1
        rwa [add_zero] at this
      have hs2 : s.q (GSym.coder s.q b) ∈ 𝒰 D := by
        have := hsw _ _ (hsw.coder h s.isHomog_q D b hb.1)
        rwa [add_zero, add_zero] at this
      have hu0 : u.q (GSym.coder u.q b) = 0 := huJ r hr b hb.2
      rw [huτ, s.jacobiator_add hs hn huV hr hb.2] at hu0
      have := congrArg (fun x ↦ (decompose 𝒰 x D : W)) hu0
      simp only [decompose_add, DirectSum.add_apply, Submodule.coe_add, decompose_zero,
        DirectSum.zero_apply, ZeroMemClass.coe_zero] at this
      rw [LinearMap.mem_ker, LinearMap.comp_apply, htτ, s.jacobiator_add hs hn hτ hr hb.2,
        weightZero_apply h hb.1, weightZero_apply h hder]
      rw [decompose_of_mem_same _ hs2, ← map_decompose_of_homog (𝒳 := 𝒰) (f := 𝓦.d)
        fun i x hx ↦ hw.d_mem hx] at this
      exact this
    exact key (mem_iSup_wordWeight h _ hc)

/-- **Transfer with weights.** Let `k` contain `ℚ`, and let the dg algebra `𝓐` of the coefficients
be zero in negative degrees. Let `p` be a surjective chain map from a complex of projective modules
in the degrees `-N, …, -1` to an `L∞`-algebroid, with acyclic kernel. If the data have compatible
weights, then the complex has the structure of an `L∞`-algebroid with the given differential for
which `p` is a strict morphism and all brackets have weight zero. -/
theorem IsWeighted.exists_lInfAlgebroid (hw : IsWeighted 𝒜 𝒰 𝓦 ℓ p hp) [Algebra ℚ k]
    (h𝓐 : 𝓐.IsNonneg) (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : ∀ i, 𝓑.deg i ≤ -1)
    {N : ℕ} (hN : ∀ j < -(N : ℤ), 𝓦.gr j = ⊥) (hp' : Function.Surjective p)
    (hd : ∀ x, p (𝓦.d x) = ℓ.q (ι 𝓜.gr (p x))) {𝓝 : FilModule 𝓐 W} (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) :
    ∃ s : LInfAlgebroid 𝓦.toGrModule, (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p ∧ HasWeight 𝓦.gr 𝒰 𝒰 0 s.q := by
  obtain ⟨u, hu, hup⟩ := exists_preLInfAlgebroid 𝓑 ℓ p hp hp' hd
  have base : ∃ s : PreLInfAlgebroid 𝓦.toGrModule, (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom s ℓ.toPreLInfAlgebroid p ∧ HasWeight 𝓦.gr 𝒰 𝒰 0 s.q ∧ s.JacobiLE 1 := by
    obtain ⟨s, hsq, hsp⟩ := hw.exists_weightZero hup
    have hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x := by
      have : s.q ∘ₗ ι 𝓦.gr = 𝓦.d := hom_ext_of_mem (𝒲 := 𝒰) fun D x hx ↦ by
        have hx' : ι 𝓦.gr x ∈ wordWeight 𝓦.gr 𝒰 D := by
          simpa using ι_mul_mem_wordWeight hw.compatible hx one_mem_wordWeight
        rw [LinearMap.comp_apply, hsq, weightZero_apply hw.compatible hx', hu,
          decompose_of_mem_same _ (hw.d_mem hx)]
      exact LinearMap.congr_fun this
    exact ⟨s, hs, hsp, by rw [hsq]; exact hasWeight_weightZero _,
      (correctable_of_isStrictHom hs hsp h𝓝).jacobiLE_one⟩
  have all : ∀ n, ∃ s : PreLInfAlgebroid 𝓦.toGrModule, (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom s ℓ.toPreLInfAlgebroid p ∧ HasWeight 𝓦.gr 𝒰 𝒰 0 s.q ∧ s.JacobiLE (n + 1) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      obtain ⟨s, hs, hsp, hsw, hJ⟩ := ih
      exact hw.exists_step h𝓐 𝓑 ⟨-1, h𝓑⟩ h𝓝 hs hsp hsw (Nat.le_add_left 1 n) hJ
  obtain ⟨s, hs, hsp, hsw, hJ⟩ := all (N + 2)
  refine ⟨{ s with jacobi := fun c ↦ ?_ }, hs, hsp, hsw⟩
  refine LinearMap.congr_fun (f := s.q ∘ₗ GSym.coder s.q) (g := 0) (hom_ext_ar fun n c hc ↦ ?_) c
  rcases le_or_gt n (N + 2 + 1) with h | h
  · exact hJ n h c hc
  · refine s.isLin_jacobiator.eq_zero_of_deg 𝓑 h𝓑 (s.isHomog_q.comp (isHomog_coder s.isHomog_q))
      (fun j hj ↦ hN j ?_) hc
    push_cast at hj ⊢
    omega

end Resolution
