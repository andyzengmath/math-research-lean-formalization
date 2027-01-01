module

public import HolFol.Correction

/-!
# Transfer of an `L∞`-algebroid along a surjection with acyclic kernel

Let `𝓐` be a dg algebra without nonzero elements of negative degree over a ring `k` which contains
the rational numbers. Let `p : 𝓦 → 𝓜` be a surjective map of dg modules over `𝓐`, where `𝓜` is an
`L∞`-algebroid with differential `ℓ.q ∘ ι` and `𝓦` is graded projective with generators in degrees
which are bounded above. If the kernel of `p` is acyclic for a finite filtration, then `𝓦` has the
structure of an `L∞`-algebroid with the given differential for which `p` is a strict morphism
(`HolFol.exists_transfer`). This is the algebraic form of Theorem `thm:adapted-transfer`.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The linear map `p` is a strict morphism: it has degree zero, it commutes with all brackets, and
the anchors of `s` are those of `t` composed with `p`. -/
structure IsStrictHom {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} (s : PreLInfAlgebroid 𝓦)
    (t : PreLInfAlgebroid 𝓜) (p : W →ₗ[A] M) : Prop where
  map_mem : ∀ i, ∀ x ∈ 𝓦.gr i, p.restrictScalars k x ∈ 𝓜.gr i
  map_q : ∀ c, p (s.q c) = t.q (GSym.map (p.restrictScalars k) map_mem c)
  map_Q : ∀ a c, s.Q a c = t.Q a (GSym.map (p.restrictScalars k) map_mem c)

/-- A strict morphism commutes with the differentials. -/
theorem IsStrictHom.map_d {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M} {s : LInfAlgebroid 𝓦.toGrModule}
    (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) {t : LInfAlgebroid 𝓜.toGrModule}
    (ht : ∀ x, t.q (ι 𝓜.gr x) = 𝓜.d x) {p : W →ₗ[A] M}
    (hp : IsStrictHom s.toPreLInfAlgebroid t.toPreLInfAlgebroid p) (x : W) :
    p (𝓦.d x) = 𝓜.d (p x) := by
  rw [← hs, hp.map_q, map_ι, ht]
  rfl

/-- The filtered dg module `𝓝` is the kernel of `p : 𝓦 → 𝓜`, its filtration is finite, and the
graded pieces of the filtration are acyclic. -/
structure IsAcyclicKernel (𝓦 : DGModule 𝓐 W) (p : W →ₗ[A] M) (𝓝 : FilModule 𝓐 W) : Prop where
  d_eq : 𝓝.d = 𝓦.d
  mem_gr : ∀ {m x}, x ∈ 𝓝.gr m ↔ x ∈ 𝓦.gr m ∧ p x = 0
  acyclic : 𝓝.Acyclic
  finite : ∃ K, 𝓝.fil K = ⊥

/-- Let `G` be a covariant derivative on a graded module with the anchor `Q`, multilinear in the
words. Then its symmetrization satisfies the Leibniz rule of the brackets of an `L∞`-algebroid. -/
theorem symm_leibniz {𝓦 : GrModule 𝓐 W} {G : W →ₗ[k] GSym 𝓦.gr →ₗ[k] W}
    {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (hG : ∀ {i j a y}, a ∈ 𝓐.gr i → y ∈ 𝓦.gr j → ∀ c,
      G (a • y) c = i.negOnePow • a • G y c + Q a (sg (GSym.gr 𝓦.gr) j c) • y)
    (hG' : ∀ {j y}, y ∈ 𝓦.gr j → IsLin 𝓦 (1 + j) (G y))
    {i j : ℤ} {a : A} {x : W} (ha : a ∈ 𝓐.gr i) (hx : x ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    symm G (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • a • symm G (ι 𝓦.gr x * c) + Q a (sg (GSym.gr 𝓦.gr) j c) • x := by
  let L : W →ₗ[k] W := i.negOnePow • (Algebra.lsmul k k W a)
  have hL : ∀ z, L z = i.negOnePow • a • z := fun z ↦ rfl
  have e : (G.compl₂ (mulι (a • x))) ∘ₗ sg 𝓦.gr (i + j) =
      ((G.compl₂ (mulι x)) ∘ₗ sg 𝓦.gr j).compr₂ L := by
    refine hom_ext_of_mem (𝒲 := 𝓦.gr) fun l z hz ↦ LinearMap.ext fun c' ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply, mulι_apply,
      sg_apply hz, map_units_smul, LinearMap.smul_apply, hL]
    rw [hG' hz ha, negOnePow_smul_smul, smul_comm a, negOnePow_smul_smul]
    congr 1
    sign
  rw [symm_ι_mul _ (𝓦.smul_mem ha hx), symm_ι_mul _ hx, hG ha hx, e, symm_comp, hL, smul_add,
    smul_add]
  abel

section Connection

variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} (𝓑 : DualBasis 𝓦)

/-- The covariant derivative `∇ y c = ∑ i, ± Q yᵢ c • eᵢ`, which differentiates the coordinates `yᵢ`
of `y` along the anchors `Q`. -/
noncomputable def conn (Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) : W →ₗ[k] GSym 𝓦.gr →ₗ[k] W :=
  (Finsupp.lsum k fun i ↦
    LinearMap.llcomp k (GSym 𝓦.gr) A W
      ((LinearMap.toSpanSingleton A W (𝓑.e i)).restrictScalars k) ∘ₗ
      LinearMap.lcomp k A (sg (GSym.gr 𝓦.gr) (𝓑.deg i)) ∘ₗ Q) ∘ₗ 𝓑.coord.restrictScalars k

omit [Module A W] [IsScalarTower k A W] in
/-- The sign operator is multiplicative; the letter `x` need not be homogeneous. -/
theorem sg_ι_mul_of_letter {𝒲 : ℤ → Submodule k W} [Decomposition 𝒲] (m : ℤ) (x : W) (c : GSym 𝒲) :
    sg (GSym.gr 𝒲) m (ι 𝒲 x * c) = ι 𝒲 (sg 𝒲 m x) * sg (GSym.gr 𝒲) m c := by
  induction x using Decomposition.inductionOn 𝒲 with
  | zero => simp
  | homogeneous x => rw [sg_ι_mul x.2, sg_apply x.2, map_units_smul, smul_mul_assoc]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

omit [IsScalarTower k A W] in
/-- The sign operator of a graded module and the action of the graded algebra. -/
theorem sg_smul_module {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) (m : ℤ) (x : W) :
    sg 𝓦.gr m (a • x) = (m * i).negOnePow • a • sg 𝓦.gr m x := by
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp
  | homogeneous x =>
    rw [sg_apply (𝓦.smul_mem ha x.2), sg_apply x.2, smul_comm a, negOnePow_smul_smul, mul_add]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

theorem conn_apply (Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A) (y : W) (c : GSym 𝓦.gr) :
    conn 𝓑 Q y c = (𝓑.coord y).sum fun i a ↦ Q a (sg (GSym.gr 𝓦.gr) (𝓑.deg i) c) • 𝓑.e i := by
  simp only [conn, LinearMap.comp_apply, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl

/-- The covariant derivative satisfies the Leibniz rule. -/
theorem conn_smul {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (hQ : ∀ {i a}, a ∈ 𝓐.gr i → IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (i + 1) (Q a))
    (hQ' : ∀ {i j a b}, a ∈ 𝓐.gr i → b ∈ 𝓐.gr j → ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    {i j : ℤ} {a : A} {y : W} (ha : a ∈ 𝓐.gr i) (hy : y ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    conn 𝓑 Q (a • y) c = i.negOnePow • a • conn 𝓑 Q y c + Q a (sg (GSym.gr 𝓦.gr) j c) • y := by
  induction c using Decomposition.inductionOn (GSym.gr 𝓦.gr) with
  | zero => simp
  | add c c' h h' => simp only [map_add, smul_add, add_smul, h, h']; abel
  | @homogeneous l c =>
    have e : Q a (sg (GSym.gr 𝓦.gr) j c) • y =
        (𝓑.coord y).sum fun ν b ↦ (Q a (sg (GSym.gr 𝓦.gr) j c) * b) • 𝓑.e ν := by
      conv_lhs => rw [← 𝓑.sum_coord y]
      rw [Finsupp.linearCombination_apply, Finsupp.smul_sum]
      simp only [mul_smul]
    rw [e, conn_apply, conn_apply, map_smul, Finsupp.sum_smul_index' (fun ν ↦ by simp),
      Finsupp.smul_sum, Finsupp.smul_sum, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun ν _ ↦ ?_
    have hν := 𝓑.coord_mem hy ν
    have hc := 𝓐.comm hν (hQ ha _ _ c.2)
    rw [smul_eq_mul, hQ' ha hν, sg_apply c.2, sg_apply c.2, map_units_smul, map_units_smul,
      map_units_smul, mul_smul_comm, hc, negOnePow_smul_smul, negOnePow_smul_smul, add_smul,
      add_comm, smul_assoc, smul_assoc, smul_mul_assoc, smul_assoc, mul_smul, smul_assoc,
      smul_assoc]
    congr 2
    sign

theorem isHomog_conn {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (hQ : ∀ {i a}, a ∈ 𝓐.gr i → IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (i + 1) (Q a))
    {j : ℤ} {y : W} (hy : y ∈ 𝓦.gr j) : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr (1 + j) (conn 𝓑 Q y) := by
  intro l c hc
  rw [conn_apply]
  refine Submodule.sum_mem _ fun ν _ ↦ ?_
  have h := 𝓦.smul_mem (hQ (𝓑.coord_mem hy ν) _ _ (sg_mem hc (𝓑.deg ν))) (𝓑.e_mem ν)
  rwa [show l + (j - 𝓑.deg ν + 1) + 𝓑.deg ν = l + (1 + j) by ring] at h

theorem isLin_conn {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (hQ : ∀ {j b}, b ∈ 𝓐.gr j → IsLin 𝓦 (j + 1) (Q b)) {j : ℤ} {y : W} (hy : y ∈ 𝓦.gr j) :
    IsLin 𝓦 (1 + j) (conn 𝓑 Q y) := by
  intro i a ha x c
  rw [conn_apply, conn_apply, Finsupp.smul_sum, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun ν _ ↦ ?_
  rw [sg_ι_mul_of_letter, sg_ι_mul_of_letter, sg_smul_module ha, map_units_smul, smul_mul_assoc,
    map_units_smul, hQ (𝓑.coord_mem hy ν) ha, negOnePow_smul_smul, smul_assoc, smul_assoc a]
  congr 1
  sign

/-- The symmetrized covariant derivative satisfies the Leibniz rule of the brackets of an
`L∞`-algebroid with the anchors `Q`. -/
theorem symm_conn_leibniz {Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A}
    (hQ : ∀ {i a}, a ∈ 𝓐.gr i → IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (i + 1) (Q a))
    (hQ' : ∀ {i j a b}, a ∈ 𝓐.gr i → b ∈ 𝓐.gr j → ∀ c,
      Q (a * b) c = (j * (i + 1)).negOnePow • (b * Q a c) + i.negOnePow • (a * Q b c))
    (hQ'' : ∀ {j b}, b ∈ 𝓐.gr j → IsLin 𝓦 (j + 1) (Q b))
    {i j : ℤ} {a : A} {x : W} (ha : a ∈ 𝓐.gr i) (hx : x ∈ 𝓦.gr j) (c : GSym 𝓦.gr) :
    symm (conn 𝓑 Q) (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • a • symm (conn 𝓑 Q) (ι 𝓦.gr x * c) +
        Q a (sg (GSym.gr 𝓦.gr) j c) • x :=
  symm_leibniz (conn_smul 𝓑 hQ hQ') (isLin_conn 𝓑 hQ'') ha hx c

end Connection

omit [IsScalarTower k A W] [IsScalarTower k A M] in
/-- A linear map of degree zero which is surjective is surjective in each degree. -/
theorem exists_mem_gr_of_surjective {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {p : W →ₗ[A] M}
    (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (hp' : Function.Surjective p) (j : ℤ) (y : M)
    (hy : y ∈ 𝓜.gr j) : ∃ x ∈ 𝓦.gr j, p x = y := by
  obtain ⟨x, rfl⟩ := hp' y
  exact ⟨_, (decompose 𝓦.gr x j).2,
    (map_decompose_of_homog hp x j).trans (decompose_of_mem_same _ hy)⟩

/-! ### The anchor of the target, composed with a linear map -/

section Pullback

variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} (t : PreLInfAlgebroid 𝓜) (p : W →ₗ[A] M)
  (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p.restrictScalars k x ∈ 𝓜.gr i)

/-- The anchor of `t` composed with a linear map `p` of degree zero. -/
noncomputable def PreLInfAlgebroid.pullQ : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A :=
  t.Q.compl₂ (GSym.map (p.restrictScalars k) hp).toLinearMap

theorem PreLInfAlgebroid.pullQ_apply (a : A) (c : GSym 𝓦.gr) :
    t.pullQ p hp a c = t.Q a (GSym.map (p.restrictScalars k) hp c) := rfl

theorem PreLInfAlgebroid.isHomog_pullQ {i : ℤ} {a : A} (ha : a ∈ 𝓐.gr i) :
    IsHomog (GSym.gr 𝓦.gr) 𝓐.gr (i + 1) (t.pullQ p hp a) :=
  fun l _ hc ↦ t.isHomog_Q ha l _ (map_mem_wt _ hp _ hc)

theorem PreLInfAlgebroid.isLin_pullQ {i : ℤ} {b : A} (hb : b ∈ 𝓐.gr i) :
    IsLin 𝓦 (i + 1) (t.pullQ p hp b) := by
  intro l a ha x c
  rw [pullQ_apply, pullQ_apply, GSym.map_ι_mul, GSym.map_ι_mul, LinearMap.restrictScalars_apply,
    LinearMap.restrictScalars_apply, map_smul]
  exact t.isLin_Q hb ha _ _

/-- Brackets which satisfy the Leibniz rule for the anchor of `t` composed with `p`, and which are
compatible with `p`, are the brackets of an `L∞`-algebroid up to the higher Jacobi identities. -/
theorem PreLInfAlgebroid.exists_of_pullQ {q : GSym 𝓦.gr →ₗ[k] W}
    (hq : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 q) (hq1 : q 1 = 0)
    (hpq : ∀ c, p (q c) = t.q (GSym.map (p.restrictScalars k) hp c))
    (hl : ∀ {i l a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr l → ∀ c, q (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • a • q (ι 𝓦.gr x * c) + t.pullQ p hp a (sg (GSym.gr 𝓦.gr) l c) • x) :
    ∃ s : PreLInfAlgebroid 𝓦, s.q = q ∧ s.Q = t.pullQ p hp := by
  refine ⟨{ q := q
            Q := t.pullQ p hp
            isHomog_q := hq
            q_one := hq1
            isHomog_Q := t.isHomog_pullQ p hp
            Q_one := fun a ↦ by rw [pullQ_apply, map_one, t.Q_one]
            Q_mul := fun ha hb c ↦ t.Q_mul ha hb _
            isLin_Q := t.isLin_pullQ p hp
            leibniz := hl
            Q_Q := fun {i a} ha c ↦ ?_ }, rfl, rfl⟩
  have h1 : ins (t.pullQ p hp a) (t.pullQ p hp) c =
      ins (t.Q a) t.Q (GSym.map (p.restrictScalars k) hp c) :=
    ins_map _ hp .id .id (fun _ ↦ rfl) (fun _ _ ↦ rfl) c
  rw [h1, pullQ_apply, map_coder _ hp hpq]
  exact t.Q_Q ha _

end Pullback

/-- The first step of the transfer: there are brackets on `𝓦` with the given differential which are
compatible with `p` and with the anchors, but which need not satisfy the higher Jacobi
identities. -/
theorem exists_preLInfAlgebroid [Algebra ℚ k] {𝓦 : DGModule 𝓐 W} (𝓑 : DualBasis 𝓦.toGrModule)
    {𝓜 : GrModule 𝓐 M} (ℓ : LInfAlgebroid 𝓜) (p : W →ₗ[A] M)
    (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (hp' : Function.Surjective p)
    (hd : ∀ x, p (𝓦.d x) = ℓ.q (ι 𝓜.gr (p x))) :
    ∃ s : PreLInfAlgebroid 𝓦.toGrModule, (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom s ℓ.toPreLInfAlgebroid p := by
  let P : GSym 𝓦.gr →ₐ[k] GSym 𝓜.gr := GSym.map (p.restrictScalars k) hp
  have hPι : ∀ x c, P (ι 𝓦.gr x * c) = ι 𝓜.gr (p x) * P c := GSym.map_ι_mul _ hp
  have hPsg : ∀ m c, P (sg (GSym.gr 𝓦.gr) m c) = sg (GSym.gr 𝓜.gr) m (P c) := map_sg _ hp
  have hPgr : ∀ {i c}, c ∈ GSym.gr 𝓦.gr i → P c ∈ GSym.gr 𝓜.gr i := fun hc ↦ map_mem_wt _ hp _ hc
  -- the anchors
  let Q : A →ₗ[k] GSym 𝓦.gr →ₗ[k] A := ℓ.pullQ p hp
  have hQP : ∀ a c, Q a c = ℓ.Q a (P c) := fun _ _ ↦ rfl
  -- the symmetrized covariant derivative
  let B : GSym 𝓦.gr →ₗ[k] W := symm (conn 𝓑 Q)
  have hB : IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 B :=
    isHomog_symm fun i x hx ↦ isHomog_conn 𝓑 (ℓ.isHomog_pullQ p hp) hx
  have hB' : ∀ {i j a x}, a ∈ 𝓐.gr i → x ∈ 𝓦.gr j → ∀ c, B (ι 𝓦.gr (a • x) * c) =
      i.negOnePow • a • B (ι 𝓦.gr x * c) + Q a (sg (GSym.gr 𝓦.gr) j c) • x :=
    fun ha hx c ↦ symm_conn_leibniz 𝓑 (ℓ.isHomog_pullQ p hp)
      (fun ha hb _ ↦ ℓ.Q_mul ha hb _) (ℓ.isLin_pullQ p hp) ha hx c
  -- its defect, and the correction
  let Δ : GSym 𝓦.gr →ₗ[k] M := p.restrictScalars k ∘ₗ B - ℓ.q ∘ₗ P.toLinearMap
  have hΔP : ∀ c, Δ c = p (B c) - ℓ.q (P c) := fun _ ↦ rfl
  have hΔ : IsHomog (GSym.gr 𝓦.gr) 𝓜.gr 1 Δ := fun i c hc ↦
    sub_mem (hp _ _ (hB i c hc)) (ℓ.isHomog_q i _ (hPgr hc))
  have hΔ' : IsLin 𝓦.toGrModule 1 Δ := by
    intro i a ha x c
    induction x using Decomposition.inductionOn 𝓦.gr with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, add_mul, hx, hy]
    | @homogeneous j x =>
      rw [hΔP, hΔP, hB' ha x.2, hPι, hPι, map_smul, ℓ.leibniz ha (hp _ _ x.2), hQP, hPsg, map_add,
        ← LinearMap.coe_restrictScalars k p, map_units_smul, LinearMap.coe_restrictScalars,
        map_smul, map_smul, one_mul, smul_sub, smul_sub]
      abel
  obtain ⟨Δ', hΔ1, hΔ2, hΔ3⟩ := exists_isLin_lift 𝓑 (𝒩 := 𝓦.gr) 𝓦.smul_mem p
    (exists_mem_gr_of_surjective hp hp') hΔ hΔ'
  -- the brackets
  let f : ℕ → GSym 𝓦.gr →ₗ[k] W := fun n ↦
    if n = 0 then 0 else if n = 1 then 𝓦.d ∘ₗ letter 𝓦.gr else B - Δ'
  have hf2 : ∀ n, f (n + 2) = B - Δ' := fun n ↦ by simp [f]
  have hf : ∀ n, IsHomog (GSym.gr 𝓦.gr) 𝓦.gr 1 (f n) := by
    rintro (_ | _ | n)
    · exact isHomog_zero 1
    · intro i c hc
      have h := isHomog_letter i c hc
      rw [add_zero] at h
      exact 𝓦.d_mem h
    · rw [hf2]
      exact hB.sub hΔ1
  let q : GSym 𝓦.gr →ₗ[k] W := glue f
  have hq0 : ∀ c ∈ ar 𝓦.gr 0, q c = 0 := fun c hc ↦ glue_apply f hc
  have hq1 : ∀ c ∈ ar 𝓦.gr 1, q c = 𝓦.d (letter 𝓦.gr c) := fun c hc ↦ glue_apply f hc
  have hq2 : ∀ n, ∀ c ∈ ar 𝓦.gr (n + 2), q c = B c - Δ' c := fun n c hc ↦ by
    rw [show q c = f (n + 2) c from glue_apply f hc, hf2, LinearMap.sub_apply]
  have hqι : ∀ x, q (ι 𝓦.gr x) = 𝓦.d x := fun x ↦ by
    induction x using Decomposition.inductionOn 𝓦.gr with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | homogeneous x => rw [hq1 _ (ι_mem_wt (w := fun _ ↦ 1) x.2), letter_ι]
  have hpq : ∀ c, p (q c) = ℓ.q (P c) := by
    refine LinearMap.congr_fun (f := p.restrictScalars k ∘ₗ q) (g := ℓ.q ∘ₗ P.toLinearMap)
      (hom_ext_ar fun n c hc ↦ ?_)
    change p (q c) = ℓ.q (P c)
    rcases n with _ | _ | n
    · rw [hq0 c hc, map_zero, eq_counit_smul_one hc, map_smul, map_one, map_smul, ℓ.q_one,
        smul_zero]
    · rw [eq_ι_letter_of_mem_ar_one hc, hqι, hd]
      exact congrArg ℓ.q (map_ι (𝒲 := 𝓦.gr) (p.restrictScalars k) hp _).symm
    · rw [hq2 n c hc, map_sub, hΔ3, hΔP, sub_sub_cancel]
  obtain ⟨s, hsq, hsQ⟩ := ℓ.exists_of_pullQ p hp (isHomog_glue hf) (hq0 1 (one_mem_wt _)) hpq
    fun {i j a x} ha hx c ↦ by
      induction c using Decomposition.inductionOn (ar 𝓦.gr) with
      | zero => simp
      | add c c' h h' => simp only [mul_add, map_add, smul_add, add_smul, h, h']; abel
      | @homogeneous n c =>
        obtain ⟨c, hc⟩ := c
        change q (ι 𝓦.gr (a • x) * c) =
          i.negOnePow • a • q (ι 𝓦.gr x * c) + Q a (sg (GSym.gr 𝓦.gr) j c) • x
        have hax := 𝓦.smul_mem ha hx
        rcases n with _ | n
        · rw [eq_counit_smul_one hc]
          simp only [mul_smul_comm, mul_one, map_smul, hqι, 𝓦.d_smul ha, sg_one, hQP, map_one,
            ℓ.Q_one]
          rw [smul_add, smul_assoc, add_comm, smul_comm a (counit 𝓦.gr c),
            smul_comm i.negOnePow (counit 𝓦.gr c)]
        · rw [hq2 n _ (ι_mul_mem_ar hax hc), hq2 n _ (ι_mul_mem_ar hx hc), hB' ha hx, hΔ2 ha,
            one_mul, smul_sub, smul_sub]
          abel
  exact ⟨s, fun x ↦ by rw [hsq]; exact hqι x, hp, fun c ↦ by rw [hsq]; exact hpq c,
    fun a c ↦ by rw [hsQ]; rfl⟩

/-- **Transfer of `L∞`-algebroids** (the algebraic form of Theorem `thm:adapted-transfer`). -/
theorem exists_transfer [Algebra ℚ k] (h𝓐 : 𝓐.IsNonneg) {𝓦 : DGModule 𝓐 W}
    (𝓑 : DualBasis 𝓦.toGrModule) (h𝓑 : 𝓑.BoundedAbove) {𝓜 : GrModule 𝓐 M} (ℓ : LInfAlgebroid 𝓜)
    (p : W →ₗ[A] M) (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (hp' : Function.Surjective p)
    (hd : ∀ x, p (𝓦.d x) = ℓ.q (ι 𝓜.gr (p x))) {𝓝 : FilModule 𝓐 W} (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) :
    ∃ s : LInfAlgebroid 𝓦.toGrModule, (∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x) ∧
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid p := by
  obtain ⟨s, hs, hsp⟩ := exists_preLInfAlgebroid 𝓑 ℓ p hp hp' hd
  obtain ⟨K, hK⟩ := h𝓝.finite
  have hι : ∀ {i x}, x ∈ 𝓝.gr i → ∀ c,
      GSym.map (p.restrictScalars k) hsp.map_mem (ι 𝓦.gr x * c) = 0 := fun {i x} hx c ↦ by
    rw [map_mul, map_ι, LinearMap.coe_restrictScalars, (h𝓝.mem_gr.1 hx).2, map_zero, zero_mul]
  have hc : s.Correctable 𝓝 :=
    { q_ι := hs
      d_eq := h𝓝.d_eq
      gr_le := fun m x hx ↦ (h𝓝.mem_gr.1 hx).1
      q_mem := fun {i j x c} hx hc ↦ h𝓝.mem_gr.2
        ⟨s.isHomog_q _ _ (ι_mul_mem_gr (h𝓝.mem_gr.1 hx).1 hc), by rw [hsp.map_q, hι hx, map_zero]⟩
      Q_eq_zero := fun hx a c ↦ by rw [hsp.map_Q, hι hx, map_zero]
      jacobiator_mem := fun i c hc ↦ h𝓝.mem_gr.2
        ⟨(s.isHomog_q.comp (isHomog_coder s.isHomog_q)) i c hc, by
          rw [LinearMap.comp_apply, hsp.map_q, map_coder _ hsp.map_mem hsp.map_q, ℓ.jacobi]⟩ }
  obtain ⟨t, htQ, htι, ht⟩ := hc.exists_lInfAlgebroid h𝓐 𝓑 h𝓑 h𝓝.acyclic hK
  refine ⟨t, htι, hsp.map_mem, ?_, fun a c ↦ by rw [htQ, hsp.map_Q]⟩
  have h0 : p.restrictScalars k ∘ₗ (t.q - s.q) = 0 :=
    hom_ext_of_mem (𝒲 := GSym.gr 𝓦.gr) fun i c hc ↦ (h𝓝.mem_gr.1 (ht i c hc)).2
  intro c
  have h := LinearMap.congr_fun h0 c
  rw [LinearMap.comp_apply, LinearMap.sub_apply, map_sub, LinearMap.zero_apply, sub_eq_zero] at h
  exact h.trans (hsp.map_q c)

omit [IsScalarTower k A W] in
/-- A multilinear map of degree `m` vanishes on words with `n` letters if the generators have degree
at most `b` and the target is zero in all degrees up to `n * b + m`. -/
theorem IsLin.eq_zero_of_deg {N : Type*} [AddCommGroup N] [Module k N] [Module A N]
    {𝓦 : GrModule 𝓐 W} (𝓑 : DualBasis 𝓦) {b : ℤ} (hb : ∀ i, 𝓑.deg i ≤ b)
    {𝒩 : ℤ → Submodule k N} {m : ℤ} {f : GSym 𝓦.gr →ₗ[k] N} (hf : IsHomog (GSym.gr 𝓦.gr) 𝒩 m f)
    (hf' : IsLin 𝓦 m f) {n : ℕ} (h𝒩 : ∀ j ≤ n * b + m, 𝒩 j = ⊥) {c : GSym 𝓦.gr}
    (hc : c ∈ ar 𝓦.gr n) : f c = 0 := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]
  | mem c h =>
    obtain ⟨l, hl, rfl⟩ := h
    induction hl generalizing m f with
    | one =>
      have h := hf _ _ (one_mem_wt _)
      rw [h𝒩 _ (by simp)] at h
      exact (Submodule.mem_bot k).1 h
    | @cons i x hx l c hc ih =>
      have key : ∀ ν, f (ι 𝓦.gr (𝓑.e ν) * c) = 0 := fun ν ↦ by
        refine ih (isHomog_curry hf (𝓑.e_mem ν)) (hf'.curry (𝓑.e_mem ν)) fun j hj ↦ h𝒩 j ?_
        have hν := hb ν
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one,
          add_mul, one_mul]
        omega
      rw [← 𝓑.sum_coord x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_mul,
        map_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [hf' (𝓑.coord_mem hx ν), key, smul_zero, smul_zero]

end HolFol
