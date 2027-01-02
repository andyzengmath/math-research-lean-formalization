module

public import Resolution.Analysis.GradedBundles
public import Resolution.Analysis.Taylor

/-!
# Graded free modules as graded vector bundles

Let `V` be an open subset of a normed space, and let `A` be a homogeneous matrix of polynomials in
the normal variables whose coefficients are smooth functions on `V`. The graded free modules over
these polynomials are the graded vector bundles over `V` whose slots are trivial line bundles, and
`A` is a map of degree zero between them (`GradedBundle.ofMatrix`).

* In every degree `D`, two matrices form an exact sequence of sheaves in the sense of `SheafExact`
  for their actions on the coefficients of weight `D` if and only if the maps of degree zero form an
  exact sequence of sheaves of sections (`GradedBundle.sheafExact_ofMatrix_iff`).
* The formal power series whose coefficients are sections over `V` are the vectors of formal power
  series with coefficients in the smooth functions on `V` (`GradedBundle.freeSeriesEquiv`), and the
  map of `A` acts on them by the completed matrix (`GradedBundle.freeSeriesEquiv_onSeries`).

So the theorem on completed complexes of graded free modules,
`GradedComplex.SheafExact.exact_completion`, is a special case of the theorem for graded vector
bundles, `GradedBundle.exact_onSeries_of_complex`. The last statement of this file is this
derivation.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Manifold Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c l m n : ℕ}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ} {w₂ : Fin l → ℤ}

namespace GradedBundle

/-- A homogeneous matrix of polynomials whose coefficients are smooth functions on `V` is a map of
degree zero between graded vector bundles over `V` whose slots are trivial line bundles. -/
def ofMatrix (A : Matrix (Fin m) (Fin n) (Poly V c)) (hA : Homogeneous w₀ w₁ A) :
    (free (c := c) (I := 𝓘(ℝ, E)) (M := V) w₁).Hom (free w₀) where
  coeff i j k := SectionSheaf.Hom.smul _ (mem_smoothOn_iff_contMDiff.mp ((A i j).coeff k).2)
  coeff_eq_zero i j k ne s v := by
    have zero : ((A i j).coeff k).1 s = 0 := by
      rw [show (A i j).coeff k = 0 from of_not_not fun h ↦ ne (hA i j k h)]
      rfl
    change ((A i j).coeff k).1 s • v = 0
    rw [zero, zero_smul]

/-- On the fibres over `s` the map of a matrix is the product with the completed matrix whose
coefficients are evaluated at `s`. -/
theorem ofMatrix_onFibre (A : Matrix (Fin m) (Fin n) (Poly V c)) (hA : Homogeneous w₀ w₁ A) (s : V)
    (v : Fin n → MvPowerSeries (Fin c) ℝ) :
    (ofMatrix A hA).onFibre s v = completion (A.map (fibre s)) *ᵥ v := by
  funext i k
  change ∑ j : Fin n, ∑ p ∈ Finset.antidiagonal k, ((A i j).coeff p.1).1 s * v j p.2 =
    MvPowerSeries.coeff k (∑ j, (fibre s (A i j) : MvPowerSeries (Fin c) ℝ) * v j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [MvPolynomial.coeff_coe, coeff_fibre]
  rfl

/-- The coefficients of weight `D` of the image of a formal power series over `s` under the map of a
matrix. -/
theorem ofMatrix_onFibre_slot (A : Matrix (Fin m) (Fin n) (Poly V c)) (hA : Homogeneous w₀ w₁ A)
    (s : V) (v : Fin n → MvPowerSeries (Fin c) ℝ) {D : ℤ} (x : Slot c w₀ D) :
    (ofMatrix A hA).onFibre s v x.1.1 x.1.2 =
      ∑ y : Slot c w₁ D, (slotMatrix w₀ w₁ A D x y).1 s * v y.1.1 y.1.2 := by
  rw [ofMatrix_onFibre]
  refine (congrFun (seriesSlot_mulVec (hA.map _) D v) x).trans (Finset.sum_congr rfl fun y _ ↦ ?_)
  exact congrArg (· * v y.1.1 y.1.2)
    (congrFun (congrFun (slotMatrix_map (evalAt s : smoothOn V →+* ℝ) A D) x) y)

/-! ### Exact sequences of sheaves -/

section Sheaf

variable {U : Opens V} {V' : Opens E}

/-- A function on an open subset of `V` is smooth if and only if it is the restriction of a function
on the manifold `V` that is smooth at the points of this subset. -/
private theorem mem_smoothOn_iff_exists (le : V' ≤ V) (h : ∀ s : V, s ∈ U ↔ (s : E) ∈ V')
    {f : V' → ℝ} : f ∈ smoothOn V' ↔ ∃ τ : V → ℝ,
      (∀ s ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ τ s) ∧ ∀ s : V', τ ⟨s, le s.2⟩ = f s := by
  constructor
  · rintro ⟨g, hg, e⟩
    exact ⟨fun s ↦ g s, fun s hs ↦ contMDiffAt_subtype_iff.mpr <| contMDiffAt_iff_contDiffAt.mpr <|
      hg.contDiffAt (V'.isOpen.mem_nhds ((h s).mp hs)), e⟩
  · rintro ⟨τ, hτ, e⟩
    have ext (s : V) : Function.extend Subtype.val τ 0 (s : E) = τ s :=
      Subtype.val_injective.extend_apply τ 0 s
    refine ⟨_, fun s hs ↦ ?_, fun s ↦ (ext ⟨s, le s.2⟩).trans (e s)⟩
    have smooth := hτ ⟨s, le hs⟩ ((h ⟨s, le hs⟩).mpr hs)
    rw [← funext ext] at smooth
    exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp smooth)).contDiffWithinAt

/-- A section of degree `D` of a graded free module over an open subset of `V` is given by its
coefficients of weight `D`, which are smooth functions on this subset. -/
private def slotEquiv (w : Fin n → ℤ) (D : ℤ) (le : V' ≤ V) (h : ∀ s : V, s ∈ U ↔ (s : E) ∈ V') :
    ((free (c := c) (I := 𝓘(ℝ, E)) (M := V) w).toGradedSheaf.part D).sections U ≃
      (Slot c w D → smoothOn V') where
  toFun z x := ⟨fun s ↦ (z.1 ⟨⟨s, le s.2⟩, (h _).mpr s.2⟩).1 x.1.1 x.1.2, by
    obtain ⟨τ, hτ, e⟩ := z.2
    exact (mem_smoothOn_iff_exists le h).mpr ⟨fun s ↦ (τ s).1 x.1.1 x.1.2,
      fun s hs ↦ SectionSheaf.smoothAt_trivial_iff.mp (hτ s hs x.1.1 x.1.2),
      fun s ↦ congrFun (congrFun (congrArg Subtype.val (e ⟨⟨s, le s.2⟩, _⟩)) x.1.1) x.1.2⟩⟩
  invFun u := ⟨fun s ↦ ⟨fun j k ↦ if hk : (k.degree : ℤ) = D - w j then
      (u ⟨(j, k), hk⟩).1 ⟨s, (h _).mp s.2⟩ else (0 : ℝ),
      fun j k ne ↦ dite_eq_right fun hk ↦ ne (eq_sub_iff_add_eq.mp hk)⟩, by
    choose τ hτ e using fun x ↦ (mem_smoothOn_iff_exists le h).mp (u x).2
    refine ⟨fun s ↦ ⟨fun j k ↦ if hk : (k.degree : ℤ) = D - w j then τ ⟨(j, k), hk⟩ s else (0 : ℝ),
      fun j k ne ↦ dite_eq_right fun hk ↦ ne (eq_sub_iff_add_eq.mp hk)⟩, fun s hs j k ↦
        SectionSheaf.smoothAt_trivial_iff.mpr ?_, fun s ↦ Subtype.ext <| funext fun j ↦
          funext fun k ↦ dite_congr rfl (fun hk ↦ e ⟨(j, k), hk⟩ ⟨s, (h _).mp s.2⟩) fun _ ↦ rfl⟩
    change ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun t ↦ if hk : (k.degree : ℤ) = D - w j then τ ⟨(j, k), hk⟩ t else 0) s
    split_ifs with hk
    · exact hτ ⟨(j, k), hk⟩ s hs
    · exact contMDiffAt_const⟩
  left_inv z := by
    refine Subtype.ext <| funext fun s ↦ Subtype.ext <| funext fun j ↦ funext fun k ↦ ?_
    change (if (k.degree : ℤ) = D - w j then (z.1 s).1 j k else 0) = (z.1 s).1 j k
    split_ifs with hk
    · rfl
    · exact ((z.1 s).2 j k fun e ↦ hk (eq_sub_iff_add_eq.mpr e)).symm
  right_inv u := funext fun x ↦ Subtype.ext <| funext fun s ↦ dite_eq_left x.2

/-- On the coefficients of weight `D` the map of a matrix acts by the matrix `slotMatrix`. -/
private theorem slotEquiv_onSections (A : Matrix (Fin m) (Fin n) (Poly V c))
    (hA : Homogeneous w₀ w₁ A) {D : ℤ} (le : V' ≤ V) (h : ∀ s : V, s ∈ U ↔ (s : E) ∈ V')
    (z : ((free (c := c) (I := 𝓘(ℝ, E)) (M := V) w₁).toGradedSheaf.part D).sections U) :
    slotEquiv w₀ D le h (((ofMatrix A hA).toGradedSheafHom.part D).onSections U z) =
      (slotMatrix w₀ w₁ A D).map (restrict le) *ᵥ slotEquiv w₁ D le h z := by
  refine funext fun x ↦ Subtype.ext <| funext fun s ↦ ?_
  exact (ofMatrix_onFibre_slot A hA ⟨s, le s.2⟩ (z.1 ⟨⟨s, le s.2⟩, (h _).mpr s.2⟩).1 x).trans
    (mulVec_val ((slotMatrix w₀ w₁ A D).map (restrict le)) (slotEquiv w₁ D le h z) x s).symm

/-- **Exact sequences of sheaves for graded free modules.** Let `B` and then `A` be two consecutive
homogeneous matrices of polynomials whose coefficients are smooth functions on `V`. In degree `D`
their maps form an exact sequence of sheaves of sections if and only if the matrices by which they
act on the coefficients of weight `D` form an exact sequence of free sheaves of modules over the
smooth functions. In `SectionSheaf.SheafExact` the first map of the sequence is the first argument,
in `SheafExact` it is the second one. -/
theorem sheafExact_ofMatrix_iff {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin n) (Fin l) (Poly V c)} (hA : Homogeneous w₀ w₁ A) (hB : Homogeneous w₁ w₂ B)
    (D : ℤ) : SectionSheaf.SheafExact ((ofMatrix B hB).toGradedSheafHom.part D)
      ((ofMatrix A hA).toGradedSheafHom.part D) ↔
        SheafExact (slotMatrix w₀ w₁ A D) (slotMatrix w₁ w₂ B D) := by
  -- an open subset of `V` as an open subset of the space, and conversely
  let outer (U : Opens V) : Opens E :=
    ⟨Subtype.val '' (U : Set V), V.isOpen.isOpenMap_subtypeVal _ U.isOpen⟩
  let inner (V' : Opens E) : Opens V :=
    ⟨Subtype.val ⁻¹' (V' : Set E), V'.isOpen.preimage continuous_subtypeVal⟩
  have outer_le (U : Opens V) : outer U ≤ V := by
    rintro _ ⟨s, _, rfl⟩
    exact s.2
  have mem_outer (U : Opens V) (s : V) : s ∈ U ↔ (s : E) ∈ outer U :=
    (Subtype.val_injective.mem_set_image (s := (U : Set V))).symm
  have mem_inner (V' : Opens E) (s : V) : s ∈ inner V' ↔ (s : E) ∈ V' := Iff.rfl
  constructor
  · rintro ⟨zero, loc⟩
    refine ⟨Matrix.ext_iff_mulVec.mpr fun u ↦ ?_, fun V' le z hz s hs ↦ ?_⟩
    · have mem_top (s : V) : s ∈ (⊤ : Opens V) ↔ (s : E) ∈ V := ⟨fun _ ↦ s.2, fun _ ↦ trivial⟩
      have cycle := congrArg (slotEquiv w₀ D le_rfl mem_top)
        (zero ⊤ ((slotEquiv w₂ D le_rfl mem_top).symm u))
      rw [slotEquiv_onSections, slotEquiv_onSections, Equiv.apply_symm_apply] at cycle
      rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
      exact cycle
    · have cycle : ((ofMatrix A hA).toGradedSheafHom.part D).onSections (inner V')
          ((slotEquiv w₁ D le (mem_inner V')).symm z) = 0 := by
        refine (slotEquiv w₀ D le (mem_inner V')).injective ?_
        rw [slotEquiv_onSections, Equiv.apply_symm_apply, hz]
        rfl
      obtain ⟨U', le', w, hs', hw⟩ := loc (inner V') _ cycle ⟨s, le hs⟩ hs
      have le'' : outer U' ≤ V' := by
        rintro _ ⟨t, ht, rfl⟩
        exact le' ht
      refine ⟨outer U', le'', slotEquiv w₂ D (le''.trans le) (mem_outer U') w, ⟨_, hs', rfl⟩, ?_⟩
      rw [← slotEquiv_onSections B hB, hw]
      exact funext fun x ↦ congrArg (fun z ↦ restrict le'' (z x))
        ((slotEquiv w₁ D le (mem_inner V')).apply_symm_apply z)
  · rintro ⟨zero, loc⟩
    refine ⟨fun U w ↦ (slotEquiv w₀ D (outer_le U) (mem_outer U)).injective ?_,
      fun U z hz s hs ↦ ?_⟩
    · rw [slotEquiv_onSections, slotEquiv_onSections, Matrix.mulVec_mulVec, ← Matrix.map_mul, zero,
        Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
      rfl
    · have cycle : (slotMatrix w₀ w₁ A D).map (restrict (outer_le U)) *ᵥ
          slotEquiv w₁ D (outer_le U) (mem_outer U) z = 0 := by
        rw [← slotEquiv_onSections A hA, hz]
        rfl
      obtain ⟨V', le', w, hs', hw⟩ := loc (outer U) (outer_le U) _ cycle s ⟨s, hs, rfl⟩
      have le := le'.trans (outer_le U)
      refine ⟨inner V', fun t ht ↦ (mem_outer U t).mpr (le' ht),
        (slotEquiv w₂ D le (mem_inner V')).symm w, hs',
        (slotEquiv w₁ D le (mem_inner V')).injective ?_⟩
      rw [slotEquiv_onSections, Equiv.apply_symm_apply, hw]
      rfl

end Sheaf

/-! ### Formal power series -/

/-- The formal power series in the normal variables whose coefficients are sections over `V` of
trivial line bundles are the vectors of formal power series with coefficients in the smooth
functions on `V`. -/
def freeSeriesEquiv (w : Fin n → ℤ) : (free (c := c) (I := 𝓘(ℝ, E)) (M := V) w).Series ⊤ ≃ₗ[ℝ]
    (Fin n → MvPowerSeries (Fin c) (smoothOn V)) where
  toFun σ j k := ⟨fun s ↦ (σ j k).1 ⟨s, Opens.mem_top s⟩, by
    obtain ⟨τ, hτ, e⟩ := (σ j k).2
    have same : τ = fun s ↦ (σ j k).1 ⟨s, Opens.mem_top s⟩ :=
      funext fun s ↦ e ⟨s, Opens.mem_top s⟩
    exact mem_smoothOn_iff_contMDiff.mpr fun s ↦
      SectionSheaf.smoothAt_trivial_iff.mp (same ▸ hτ s (Opens.mem_top s))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u j k := ⟨fun s ↦ (u j k).1 s, fun s ↦ (u j k).1 s, fun s _ ↦
    SectionSheaf.smoothAt_trivial_iff.mpr (mem_smoothOn_iff_contMDiff.mp (u j k).2 s), fun _ ↦ rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- On vectors of formal power series the map of a homogeneous matrix is the product with the
completed matrix. -/
theorem freeSeriesEquiv_onSeries (A : Matrix (Fin m) (Fin n) (Poly V c))
    (hA : Homogeneous w₀ w₁ A) (σ : (free (c := c) (I := 𝓘(ℝ, E)) (M := V) w₁).Series ⊤) :
    freeSeriesEquiv w₀ ((ofMatrix A hA).onSeries ⊤ σ) =
      completion A *ᵥ freeSeriesEquiv w₁ σ := by
  refine funext fun i ↦ MvPowerSeries.ext fun k ↦ Subtype.ext <| funext fun s ↦ ?_
  refine ((ofMatrix A hA).onSeries_apply σ i k ⟨s, Opens.mem_top s⟩).trans ?_
  change ∑ j : Fin n, ∑ p ∈ Finset.antidiagonal k,
      ((A i j).coeff p.1).1 s * (MvPowerSeries.coeff p.2 (freeSeriesEquiv w₁ σ j)).1 s =
    evalAt s (MvPowerSeries.coeff k
      (∑ j, (A i j : MvPowerSeries (Fin c) (smoothOn V)) * freeSeriesEquiv w₁ σ j))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MvPowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, MvPolynomial.coeff_coe]
  rfl

/-- Two homogeneous matrices are exact over the formal power series with coefficients in the smooth
functions on `V` if and only if their maps are exact on the formal power series with coefficients in
the sections over `V`. -/
theorem exact_onSeries_ofMatrix_iff {A : Matrix (Fin m) (Fin n) (Poly V c)}
    {B : Matrix (Fin n) (Fin l) (Poly V c)} (hA : Homogeneous w₀ w₁ A)
    (hB : Homogeneous w₁ w₂ B) :
    Function.Exact ((ofMatrix B hB).onSeries ⊤) ((ofMatrix A hA).onSeries ⊤) ↔
      Function.Exact (completion B).mulVec (completion A).mulVec := by
  refine (Function.Exact.iff_of_ladder_addEquiv (freeSeriesEquiv w₂).toAddEquiv
    (freeSeriesEquiv w₁).toAddEquiv (freeSeriesEquiv w₀).toAddEquiv
    (f₁₂ := ((ofMatrix B hB).onSeries ⊤).toAddMonoidHom)
    (f₂₃ := ((ofMatrix A hA).onSeries ⊤).toAddMonoidHom)
    (g₁₂ := (completion B).mulVecLin.toAddMonoidHom)
    (g₂₃ := (completion A).mulVecLin.toAddMonoidHom) ?_ ?_).symm
  · exact AddMonoidHom.ext fun σ ↦ (freeSeriesEquiv_onSeries B hB σ).symm
  · exact AddMonoidHom.ext fun σ ↦ (freeSeriesEquiv_onSeries A hA σ).symm

/-- A homogeneous matrix is injective over the formal power series with coefficients in the smooth
functions on `V` if and only if its map is injective on the formal power series with coefficients in
the sections over `V`. -/
theorem injective_onSeries_ofMatrix_iff {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (hA : Homogeneous w₀ w₁ A) : Function.Injective ((ofMatrix A hA).onSeries ⊤) ↔
      Function.Injective (completion A).mulVec := by
  have action : (completion A).mulVec ∘ freeSeriesEquiv w₁ =
      freeSeriesEquiv w₀ ∘ (ofMatrix A hA).onSeries ⊤ :=
    funext fun σ ↦ (freeSeriesEquiv_onSeries A hA σ).symm
  rw [← (freeSeriesEquiv w₀).injective.of_comp_iff, ← action,
    Function.Injective.of_comp_iff' _ (freeSeriesEquiv w₁).bijective]

end GradedBundle

/-- **Completed complexes of graded free modules** as a special case of the theorem for graded
vector bundles. This is the statement of `GradedComplex.SheafExact.exact_completion`. -/
example [FiniteDimensional ℝ E] {K : GradedComplex V c} (h : K.SheafExact) :
    (∀ i, Function.Exact (completion (K.d (i + 1))).mulVec (completion (K.d i)).mulVec) ∧
      ∀ i, K.length ≤ i + 1 → Function.Injective (completion (K.d i)).mulVec := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : LocallyCompactSpace V := V.isOpen.locallyCompactSpace
  have empty (i : ℕ) (hi : K.length < i) : IsEmpty (Fin (K.rank i)) := by
    rw [K.rank_eq_zero i hi]
    infer_instance
  obtain ⟨exact, injective⟩ := GradedBundle.exact_onSeries_of_complex
    (G := fun i ↦ GradedBundle.free (K.weight i)) (m := K.length)
    (fun i ↦ GradedBundle.ofMatrix (K.d i) (K.homogeneous i))
    (fun i hi j ↦ (empty i hi).elim j) (fun i D ↦ (GradedBundle.sheafExact_ofMatrix_iff
      (K.homogeneous i) (K.homogeneous (i + 1)) D).mpr (h i D)) ⊤
  exact ⟨fun i ↦ (GradedBundle.exact_onSeries_ofMatrix_iff _ _).mp (exact i),
    fun i hi ↦ (GradedBundle.injective_onSeries_ofMatrix_iff _).mp (injective i hi)⟩

end Resolution
