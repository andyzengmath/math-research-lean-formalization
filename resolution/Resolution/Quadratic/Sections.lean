module

public import Resolution.Higher.Frame
public import Resolution.Quadratic.Universal
import Resolution.Higher.Gluing

/-!
# The exterior dg model over an open set

The formulas of Proposition 9.3 also define a strict dg Lie algebroid over the smooth functions on
an open subset `U` of the tube, for example on the whole tube. If the forms have rank at least
`n - 1` at every parameter, then it is a resolution of the module of the vector fields on `U` whose
germs belong to the quadratic-orbit foliation, and it is a universal `L∞`-algebroid of this module.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Filter HolFol HolFol.GSym MvPolynomial Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)} {U : Opens (E × Coord n)}

/-! ### Existence and uniqueness -/

/-- The derivatives of the fibre coordinates in the directions of the standard basis are the entries
of the unit matrix. -/
private theorem directional_toSmooth_X (hU : ∀ x ∈ U, x.1 ∈ V) (i j : Fin n) :
    directional U (0, Pi.single i 1) (toSmooth hU (X j)) = if i = j then 1 else 0 := by
  refine Subtype.ext (funext fun x ↦ (directional_toSmooth_X_apply hU _ j x).trans ?_)
  obtain rfl | h := eq_or_ne i j <;> simp [*, Ne.symm]

/-- The derivative of a function on the base in the direction of the fibre vanishes. -/
theorem directional_toSmooth_C (hU : ∀ x ∈ U, x.1 ∈ V) (b : smoothOn V) (η : Coord n) :
    directional U (0, η) (toSmooth hU (C b)) = 0 :=
  Subtype.ext (funext fun x ↦ (directional_toSmooth_C_apply hU _ b x).trans (map_zero _))

/-- The smooth functions on an open subset `U` of the tube with the fibre coordinates, the
derivatives in the fibre directions, and the coefficients of the family of forms. -/
def quadraticDataOn (sym : B.IsSymm) (hU : ∀ x ∈ U, x.1 ∈ V) : QuadraticData ℝ (smoothOn U) n where
  coordinate i := toSmooth hU (X i)
  vertical i := directional U (0, Pi.single i 1)
  form i j := toSmooth hU (C (B i j))
  vertical_comm _ _ := lie_directional _ _
  vertical_coordinate := by exact directional_toSmooth_X hU
  vertical_form _ _ _ := by exact directional_toSmooth_C hU _ _
  symm := by exact Matrix.IsSymm.ext fun i j ↦ by rw [sym.apply i j]

/-- The restriction to an open subset `U` of the tube of a section that is constant along the
fibres. -/
def basicSectionOn (hU : ∀ x ∈ U, x.1 ∈ V) (u : Fin n → smoothOn V) : Fin n → smoothOn U :=
  fun i ↦ toSmooth hU (C (u i))

/-- The field `Xᵢⱼ` is smooth on the open subsets of the tube. -/
theorem contDiffOn_quadraticField (hU : ∀ x ∈ U, x.1 ∈ V) (i j : Fin n) :
    ContDiffOn ℝ ∞ (quadraticField B i j) U :=
  contDiffOn_const.prodMk
    ((((contDiffOn_value _).mono hU).smul contDiffOn_const).sub
      (((contDiffOn_value _).mono hU).smul contDiffOn_const))

/-- The conditions of Proposition 9.3 on a strict dg Lie algebroid over the smooth functions on an
open subset `U` of the tube. -/
structure IsQuadraticModelOn (B : Matrix (Fin n) (Fin n) (smoothOn V)) (hU : ∀ x ∈ U, x.1 ∈ V)
    (A : StrictDGLieAlgebroid ℝ (smoothOn U) (exteriorTail (smoothOn U) n)) : Prop where
  /-- The term of degree `-i` is the exterior power `⋀ⁱ⁺²`. -/
  part_eq : ∀ i, A.part i =
    (⋀[smoothOn U]^(i + 2) (Fin n → smoothOn U)).comap (exteriorTail (smoothOn U) n).subtype
  /-- On the exterior powers of degree at least three, the differential is the contraction with
  `B(ξ, ·)`. -/
  d_eq : ∀ i, ∀ a ∈ A.part (i + 1), (A.d a : ExteriorAlgebra _ _) =
    contractLeft (covector fun j ↦ toSmooth hU (gradient B j)) a
  /-- The anchor of `eᵢ ∧ eⱼ` is the derivation along the field `Xᵢⱼ = B(ξ, eᵢ) ∂ⱼ - B(ξ, eⱼ) ∂ᵢ`.
  -/
  anchor_eq : ∀ i j : Fin n, A.anchor (wedge ![Pi.single i 1, Pi.single j 1]) =
    alongFieldOn (contDiffOn_quadraticField (B := B) hU i j)
  /-- The bracket of products of basic sections is the sum over `i` and `j` of
  `(-1)ᵖ⁺ⁱ⁺ʲ⁻¹ B(uᵢ, vⱼ)` times the product of the remaining `u` and the remaining `v`, where `p` is
  the number of the `u`. In the statement this number is `p + 2`, and the indices start at zero. -/
  bracket_eq : ∀ {p q : ℕ} (u : Fin (p + 2) → Fin n → smoothOn V)
    (v : Fin (q + 2) → Fin n → smoothOn V),
    (A.bracket (wedge fun k ↦ basicSectionOn hU (u k)) (wedge fun k ↦ basicSectionOn hU (v k)) :
      ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)) =
        ∑ i : Fin (p + 2), ∑ j : Fin (q + 2),
          ((-1) ^ (p + 1 + i + j : ℕ) * toSmooth hU (C (u i ⬝ᵥ B *ᵥ v j))) •
            (ExteriorAlgebra.ιMulti _ (p + 1) (fun k ↦ basicSectionOn hU (i.removeNth u k)) *
              ExteriorAlgebra.ιMulti _ (q + 1) fun k ↦ basicSectionOn hU (j.removeNth v k))

variable (hU : ∀ x ∈ U, x.1 ∈ V)

/-- The covector of the quadratic data has the components of `B(ξ, ·)` as components. -/
private theorem quadraticDataOn_gradient (sym : B.IsSymm) :
    (quadraticDataOn sym hU).gradient = fun i ↦ toSmooth hU (gradient B i) := by
  funext i
  simp only [QuadraticData.gradient, gradient, quadraticDataOn, map_sum, map_mul]

/-- The derivation along `Xᵢⱼ` is the combination `fᵢ ∂ⱼ - fⱼ ∂ᵢ` of the derivatives in the
directions of the fibre. -/
private theorem alongFieldOn_quadraticField (i j : Fin n) :
    alongFieldOn (contDiffOn_quadraticField (B := B) hU i j) =
      toSmooth hU (gradient B i) • directional U (0, Pi.single j 1) -
        toSmooth hU (gradient B j) • directional U (0, Pi.single i 1) := by
  refine Derivation.ext fun f ↦ Subtype.ext (funext fun x ↦ ?_)
  have field : quadraticField B i j x =
      value (gradient B i) x • ((0, Pi.single j 1) : E × Coord n) -
        value (gradient B j) x • ((0, Pi.single i 1) : E × Coord n) :=
    Prod.ext (by simp [quadraticField]) (by simp [quadraticField])
  rw [alongFieldOn_apply _ (g := extend f.1) (extend_coe f.1), field, map_sub, map_smul, map_smul]
  rfl

/-- The dg Lie algebroid of the quadratic data satisfies the conditions of Proposition 9.3. -/
theorem isQuadraticModelOn_algebroid (sym : B.IsSymm) :
    IsQuadraticModelOn B hU (quadraticDataOn sym hU).algebroid where
  part_eq _ := rfl
  d_eq _ a ha := ((quadraticDataOn sym hU).differential_eq_contraction ha).trans (by
    rw [QuadraticData.contraction, quadraticDataOn_gradient]
    rfl)
  anchor_eq i j := by
    have product : ((wedge ![Pi.single i 1, Pi.single j 1] : exteriorTail (smoothOn U) n) :
        ExteriorAlgebra (smoothOn U) (Fin n → smoothOn U)) =
        ExteriorAlgebra.ι _ (Pi.single i 1) * ExteriorAlgebra.ι _ (Pi.single j 1) := by
      simp [ExteriorAlgebra.ιMulti_apply]
    have single (g : Fin n → smoothOn U) (i : Fin n) :
        ∑ k, (Pi.single i 1 : Fin n → smoothOn U) k * g k = g i := by simp [Pi.single_apply]
    have unit (i : Fin n) : (quadraticDataOn sym hU).field (Pi.single i 1) =
        directional U (0, Pi.single i 1) := by
      refine Derivation.ext fun f ↦ ?_
      rw [QuadraticData.field_apply, single]
      rfl
    rw [QuadraticData.algebroid_anchor, product, QuadraticData.anchor_ι_mul_ι, single, single, unit,
      unit, quadraticDataOn_gradient, alongFieldOn_quadraticField]
  bracket_eq u v := (quadraticDataOn sym hU).bracket_ιMulti_map
    ((toSmooth hU : Poly V n →+* smoothOn U).comp C) rfl
    (fun _ b ↦ directional_toSmooth_C hU b _) u v

/-- The standard basis vectors are basic sections. -/
theorem basicSectionOn_single (i : Fin n) :
    basicSectionOn hU (Pi.single i 1) = Pi.single i 1 := by
  funext j
  rw [basicSectionOn, Pi.single_apply, Pi.single_apply]
  split_ifs
  · rw [map_one, map_one]
  · rw [map_zero, map_zero]

/-- **An exterior dg model** (Proposition 9.3, over the smooth functions on an open subset `U` of
the tube, for example on the whole tube). For every smooth family `B` of symmetric bilinear forms
there is exactly one strict dg Lie algebroid with the terms `⋀ⁱ⁺²` in degree `-i`, the contraction
with `B(ξ, ·)` as differential, the anchor of the quadratic-orbit fields, and the given brackets of
products of basic sections. The anchor is linear over the functions and vanishes in negative
degrees, so its values on `eᵢ ∧ eⱼ` determine it. By the Leibniz rule and the skew symmetry the
given brackets determine all brackets. -/
theorem existsUnique_isQuadraticModelOn (sym : B.IsSymm) : ∃! A, IsQuadraticModelOn B hU A := by
  have h := isQuadraticModelOn_algebroid hU sym
  refine ⟨_, h, fun A h' ↦ StrictDGLieAlgebroid.ext_of_wedge h'.part_eq h.part_eq
    (fun {p} I ↦ Subtype.ext ((h'.d_eq p _ (h'.part_eq _ ▸ wedge_mem_comap _)).trans
      (h.d_eq p _ (h.part_eq _ ▸ wedge_mem_comap _)).symm)) (fun I ↦ ?_) fun I J ↦ ?_⟩
  · rw [pair_eq fun k ↦ (Pi.single (I k) 1 : Fin n → smoothOn U), h'.anchor_eq, h.anchor_eq]
  · simp only [← basicSectionOn_single hU]
    exact Subtype.ext ((h'.bracket_eq _ _).trans (h.bracket_eq _ _).symm)

/-! ### Exactness -/

variable {hU} {A : StrictDGLieAlgebroid ℝ (smoothOn U) (exteriorTail (smoothOn U) n)}

/-- The anchor of an element is the combination of the derivatives in the directions of the fibre
whose coefficients are the components of degree one of its contraction with `B(ξ, ·)`. -/
theorem IsQuadraticModelOn.anchor_eq_sum (h : IsQuadraticModelOn B hU A)
    (a : exteriorTail (smoothOn U) n) : A.anchor a =
      ∑ j, ExteriorAlgebra.ιInv (contractLeft (covector fun j ↦ toSmooth hU (gradient B j))
        (a : ExteriorAlgebra _ _)) j • directional U (0, Pi.single j 1) :=
  StrictDGLieAlgebroid.anchor_eq_sum h.part_eq
    (fun i j ↦ (h.anchor_eq i j).trans (alongFieldOn_quadraticField hU i j)) a

/-- If the forms have rank at least `n - 1`, the dg Lie algebroid is a resolution of the image of
its anchor: the elements of degree zero with zero anchor and the cycles of negative degree are
boundaries. -/
theorem IsQuadraticModelOn.exact [FiniteDimensional ℝ E] (hB : CorankLEOne B)
    (h : IsQuadraticModelOn B hU A) :
    (∀ a ∈ A.part 0, A.anchor a = 0 → ∃ b ∈ A.part 1, A.d b = a) ∧
      ∀ i, ∀ a ∈ A.part (i + 1), A.d a = 0 → ∃ b ∈ A.part (i + 2), A.d b = a := by
  refine StrictDGLieAlgebroid.exact_of_contract h.part_eq h.d_eq (fun a ha zero ↦ ?_) fun k ↦
    (exact_quadraticComplex_iff (toSmooth hU : Poly V n →+* smoothOn U) k).mp
      ((quadraticComplex B).exact_toSmooth hU (fun x ↦ quadraticComplex_smoothExact hB _ _) k)
  rw [h.part_eq] at ha
  -- the contraction of `a` is a vector, and its components are the derivatives of the coordinates
  have mem := contractLeft_mem (covector fun j ↦ toSmooth hU (gradient B j)) ha
  rw [ExteriorAlgebra.exteriorPower, pow_one] at mem
  obtain ⟨v, hv⟩ := mem
  rw [Submodule.subtype_apply] at hv
  suffices v = 0 by rw [← hv, this, map_zero]
  funext j
  have := DFunLike.congr_fun ((h.anchor_eq_sum a).symm.trans zero) (toSmooth hU (X j))
  rw [← hv, ExteriorAlgebra.ι_leftInverse _] at this
  simpa [_root_.sum_apply, directional_toSmooth_X] using this

/-! ### The image of the anchor and the universal property -/

/-- The image of the anchor is generated by the derivations along the fields `Xᵢⱼ`. -/
private theorem range_anchor_eq_span (h : IsQuadraticModelOn B hU A) :
    LinearMap.range A.anchor = Submodule.span (smoothOn U) (Set.range fun a : Fin (n * n) ↦
      alongFieldOn (contDiffOn_quadraticField (B := B) hU (finProdFinEquiv.symm a).1
        (finProdFinEquiv.symm a).2)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨b, hb, eq⟩ := A.exists_part_zero a
    rw [← eq]
    rw [h.part_eq, comap_exteriorTail_eq_span] at hb
    refine Submodule.mem_comap.mp ((Submodule.span_le.mpr ?_ : _ ≤ Submodule.comap A.anchor _) hb)
    rintro _ ⟨I, rfl⟩
    have value := h.anchor_eq (I 0) (I 1)
    rw [← pair_eq fun k ↦ (Pi.single (I k) 1 : Fin n → smoothOn U)] at value
    exact Submodule.subset_span ⟨finProdFinEquiv (I 0, I 1), by
      simpa only [Equiv.symm_apply_apply] using value.symm⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨_, h.anchor_eq _ _⟩

/-- The image of the anchor of the exterior dg model consists of the derivations along the smooth
vector fields on `U` whose germs belong to the quadratic-orbit foliation. -/
theorem IsQuadraticModelOn.mem_range_anchor [FiniteDimensional ℝ E] (h : IsQuadraticModelOn B hU A)
    {D : Derivation ℝ (smoothOn U) (smoothOn U)} :
    D ∈ LinearMap.range A.anchor ↔
      ∃ (Y : E × Coord n → E × Coord n) (hY : ContDiffOn ℝ ∞ Y U),
        (∀ x : U, (Y : Germ (𝓝 (x : E × Coord n)) (E × Coord n)) ∈ quadraticModule B x) ∧
          alongFieldOn hY = D := by
  rw [range_anchor_eq_span h]
  exact mem_span_alongFieldOn_iff fun _ ↦ contDiffOn_quadraticField hU _ _

/-- **Universality of the exterior dg model** (Proposition 9.3, over the smooth functions on an open
subset `U` of the tube). Let the forms have rank at least `n - 1` at every parameter, let `A` be the
exterior dg model over `U`, and let `ℓ` be the `L∞`-algebroid that `A` defines after the shift by
one (`HolFol.DGLieAlgebroid.exists_isShift`). Let `𝓕` be the image of the anchor of `A`; it consists
of the derivations along the smooth fields on `U` whose germs belong to the quadratic-orbit
foliation (`IsQuadraticModelOn.mem_range_anchor`). Then:

* `ℓ` is a geometric resolution of `𝓕`: an `L∞`-algebroid on graded projective modules in negative
  degrees for which the complex with the anchor as augmentation is exact.
* Let `X` be an `L∞`-algebroid over the smooth functions on `U` on graded projective modules in
  negative degrees, of any rank and of any length, whose anchor takes values in the foliation. Then
  there is an `L∞`-morphism from `X` to `ℓ`. The simplicial set of these morphisms, whose
  `m`-simplices have coefficients in the polynomial forms on the `m`-simplex, is a contractible Kan
  complex. In particular any two `L∞`-morphisms from `X` to `ℓ` are homotopic. -/
theorem IsQuadraticModelOn.universal [FiniteDimensional ℝ E] (hB : CorankLEOne B)
    (h : IsQuadraticModelOn B hU A) {ℓ : LInfAlgebroid A.dgModule.shift.toGrModule}
    (hℓ : A.toDGLie.IsShift ℓ) :
    LInfAlgebroidCat.IsResolution ⟨_, A.dgModule.shift, ℓ, hℓ.q_eq_d⟩ (LinearMap.range A.anchor) ∧
      ∀ (X : LInfAlgebroidCat (Cdga.ofComm ℝ (smoothOn U)))
        [Module.Projective (smoothOn U) X.carrier], (∀ i, 0 ≤ i → X.dg.gr i = ⊥) →
        (∀ a, ∃ (Y : E × Coord n → E × Coord n) (hY : ContDiffOn ℝ ∞ Y U),
          (∀ x : U, (Y : Germ (𝓝 (x : E × Coord n)) (E × Coord n)) ∈ quadraticModule B x) ∧
            X.str.anchor a = alongFieldOn hY) →
        Nonempty (LInfHom X.str.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid) ∧
          IsContractibleKan (mapSSet X.str_ι hℓ.q_eq_d) := by
  obtain ⟨r, universal⟩ := A.universal (h.exact hB) hℓ
  refine ⟨r, fun X _ neg hX ↦ universal X neg fun a ↦ ?_⟩
  obtain ⟨Y, hY, mem, eq⟩ := hX a
  exact h.mem_range_anchor.2 ⟨Y, hY, mem, eq.symm⟩

end Resolution
