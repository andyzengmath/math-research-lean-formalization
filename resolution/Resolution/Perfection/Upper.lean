module

public import Resolution.Freeness
public import Resolution.Main
public import Resolution.Perfection.Tor
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Constant ranks and vanishing of Tor in the upper resolving degrees

Let `A` be the first matrix of a fibrewise exact homogeneous complex `F₀ ← F₁ ← ⋯` in `c` normal
variables, and let `i ≥ 1` and `i ≥ c - 1`. The differential `Fᵢ₊₁ → Fᵢ` has constant rank on the
product of the parameter set and the unit normal sphere, and the complex is exact at `Fᵢ` over the
smooth germs (`GradedComplex.smoothExact_upper`). So the groups `Torᵢ` of the smooth germs with the
cokernel of `A` over the polynomials vanish in these degrees, and the groups with the image of `A`
vanish for `i ≥ max 1 (c - 2)` (Proposition 6.7 of the paper).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open scoped Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V V' : Opens E} {c m n : ℕ}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-- **Constant ranks in the upper resolving degrees** (Proposition 6.7). If `c ≤ i + 2`, then the
differential `Fᵢ₊₂ → Fᵢ₊₁` of a fibrewise exact complex has constant rank on `V` times the unit
normal sphere. -/
theorem GradedComplex.constantSphereRank_upper (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s)
    {i : ℕ} (hi : c ≤ i + 2) : ConstantSphereRank (K.d (i + 1)) := by
  obtain ⟨r, hr⟩ := K.exists_rank_eq ex (i := i + 1) hi
  refine ⟨r, fun s y hy ↦ hr s y ?_⟩
  rintro rfl
  simp at hy

/-- The vanishing of `Tor` in the upper resolving degrees over the parameter set of the complex. -/
private theorem upper_isZero_tor [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (st : K.StartsWith w₀ w₁ A) (s : V) (y : Coord c) :
    letI := germAlgebra s y
    (∀ i, 1 ≤ i → c ≤ i + 1 → IsZero (((Tor (ModuleCat (Poly V c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
        (ModuleCat.of _ ((Fin m → Poly V c) ⧸ LinearMap.range A.mulVecLin)))) ∧
    ∀ i, 1 ≤ i → c ≤ i + 2 → IsZero (((Tor (ModuleCat (Poly V c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
        (ModuleCat.of _ (LinearMap.range A.mulVecLin))) := by
  let := germAlgebra s y
  have exP (i : ℕ) : Function.Exact (K.d (i + 1)).mulVec (K.d i).mulVec :=
    exact_of_forall_fibre (K.homogeneous (i + 1)) (K.hreal ex (i + 1)) fun s ↦ ex s i
  obtain ⟨e₀, e₁, -, -, entry⟩ := st
  obtain rfl : A = (K.d 0).submatrix e₀ e₁ := Matrix.ext fun a b ↦ (entry a b).symm
  -- The renumbering gives isomorphisms of the cokernels and of the images of `K.d 0` and `A`.
  let cokernel := Submodule.Quotient.equiv _ _ _ (map_range_mulVecLin_submatrix (K.d 0) e₀ e₁)
  let image := rangeSubmatrixEquiv (K.d 0) e₀ e₁
  refine ⟨fun i h1 hi ↦ ?_, fun i h1 hi ↦ ?_⟩ <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  · exact ((isZero_tor_iff_of_presentation K.d exP (Submodule.mkQ_surjective _)
      (LinearMap.exact_map_mkQ_range _) (SmoothGerm ((s : E), y))).mpr
        (K.smoothExact_upper ex (by lia) s y)).of_iso
          (((Tor _ _).obj _).mapIso cokernel.toModuleIso).symm
  · exact (isZero_tor_of_exact K.d exP _ (K.smoothExact_upper ex (by lia) s y)).of_iso
      (((Tor _ _).obj _).mapIso image.toModuleIso).symm

/-- **Tor in the upper resolving degrees** (Proposition 6.7). Let a fibrewise exact homogeneous
complex start with the matrix `A`, let `V'` be an open subset of `V`, and let `(s, y)` be a point of
the tube over `V'`. Over the polynomials with smooth coefficients on `V'`:

* `Torᵢ` of the smooth germs at `(s, y)` and the cokernel of `A` vanishes for `i ≥ 1`, `i ≥ c - 1`;
* `Torᵢ` of the smooth germs at `(s, y)` and the image of `A` vanishes for `i ≥ 1`, `i ≥ c - 2`. -/
theorem GradedComplex.isZero_tor_upper [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (st : K.StartsWith w₀ w₁ A) (le : V' ≤ V) (s : V') (y : Coord c) :
    letI := germAlgebra s y
    (∀ i, 1 ≤ i → c ≤ i + 1 → IsZero (((Tor (ModuleCat (Poly V' c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of _
        ((Fin m → Poly V' c) ⧸ LinearMap.range (A.map (Resolution.shrink le)).mulVecLin)))) ∧
    ∀ i, 1 ≤ i → c ≤ i + 2 → IsZero (((Tor (ModuleCat (Poly V' c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of _
        (LinearMap.range (A.map (Resolution.shrink le)).mulVecLin))) :=
  upper_isZero_tor (K.shrink le) (fun s ↦ (ex ⟨s.1, le s.2⟩).shrink le) (st.shrink le) s y

/-- The vanishing of `Tor` in the upper resolving degrees under (H-real), without reference to a
resolution. Let `c ≥ 1`, and let the homogeneous matrix `A` satisfy (H-real). Then every parameter
has a neighborhood such that over all smaller open sets the groups `Torᵢ` of the smooth germs with
the cokernel of `A` vanish for `i ≥ 1`, `i ≥ c - 1`, and those with the image of `A` vanish for
`i ≥ 1`, `i ≥ c - 2`. -/
theorem isZero_tor_of_hreal [FiniteDimensional ℝ E] (hc : 1 ≤ c)
    (A : Matrix (Fin m) (Fin n) (Poly V c)) (hA : Homogeneous w₀ w₁ A) (h : HReal w₁ A) (s₀ : V) :
    ∃ (V' : Opens E) (le : V' ≤ V), (s₀ : E) ∈ V' ∧
      ∀ (U : Opens E) (le' : U ≤ V') (s : U) (y : Coord c),
        letI := germAlgebra s y
        (∀ i, 1 ≤ i → c ≤ i + 1 → IsZero (((Tor (ModuleCat (Poly U c)) i).obj
          (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of _
            ((Fin m → Poly U c) ⧸
              LinearMap.range (A.map (shrink (le'.trans le))).mulVecLin)))) ∧
        ∀ i, 1 ≤ i → c ≤ i + 2 → IsZero (((Tor (ModuleCat (Poly U c)) i).obj
          (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of _
            (LinearMap.range (A.map (shrink (le'.trans le))).mulVecLin))) := by
  obtain ⟨V', le, hs, K, st, -, -, ex⟩ := relative_graded_resolution hc A hA h s₀
  refine ⟨V', le, hs, fun U le' s y ↦ ?_⟩
  have := K.isZero_tor_upper ex st le' s y
  rwa [map_shrink_shrink] at this

end Resolution
