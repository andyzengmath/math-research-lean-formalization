module

public import Resolution.Stalks.Basic
public import Resolution.Stalks.Tor
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Resolution.Perfection.Main
import Resolution.Perfection.Upper

/-!
# Tor-independence and realization over the stalks of the sheaf of polynomials

Let `A` be a polynomial matrix with smooth coefficients on the open set `V` of the parameter space,
and let `(s, y)` be a point of the tube over `V`. Over the stalk `PolyGerm s c` at `s` of the sheaf
`𝒫` of polynomials, let `M` be the image of `A` and `N` its cokernel. These are the stalks of the
image and of the cokernel of `A` as a map of sheaves of modules over `𝒫`. Let `S` be the ring of the
smooth germs at `(s, y)`.

In the paper the tensor products and the sheaves Tor over `𝒫` are formed on the tube, over the
inverse image of `𝒫`. The stalk of this inverse image at `(s, y)` is `PolyGerm s c`. The stalk of a
tensor product is the tensor product of the stalks (`stalkTensorEquiv`, for presheaves of modules),
and the stalk of a sheaf Tor is the group Tor of the stalks. So the assertions of the paper are
expressed here by tensor products and groups Tor over `PolyGerm s c`. The inverse image and the
sheaves Tor are not defined in this package, and it is not proved that the stalks of a sheaf Tor are
the groups Tor of the stalks.

* The natural map from `S ⊗ M` to the free module over `S` (`stalkComparison`) has the stalk of the
  smooth image of `A` as its image (`range_stalkComparison`). If it is injective, it is an
  isomorphism of `S ⊗ M` with this stalk (`stalkRealizationEquiv`).
* The kernel of this map is isomorphic to `Tor₁(S, N)` as a module over `S`
  (`kerStalkComparisonEquiv`). This is the remark after Proposition 6.7 of the paper.
* Theorem 5.3: if the smooth image of the first matrix of a finite graded resolution `K` is locally
  perfect at a point of the zero section, then for all parameters `s` near this point and all `y`
  the natural map is injective and the groups `Torᵢ(S, M)` vanish for `i > 0`
  (`GradedComplex.stalk_torIndependent_of_locallyPerfect`). The converse also holds
  (`GradedComplex.locallyPerfect_iff_stalk`), and it suffices to know the two conclusions for small
  `y` (`GradedComplex.locallyPerfect_iff_stalk_ball`). At a given point `(s, y)` the two conclusions
  together are equivalent to the exactness of `K` over `S` (`GradedComplex.smoothExact_iff_stalk`).
* Proposition 6.7: under (H-real) and for `c ≥ 1` the groups `Torᵢ(S, N)` vanish for `i ≥ 1`,
  `i ≥ c - 1`, and the groups `Torᵢ(S, M)` vanish for `i ≥ 1`, `i ≥ c - 2`
  (`stalk_isZero_tor_of_hreal`).
* Theorem 7.2: under (H-real) the natural map is injective if `1 ≤ c ≤ 3`
  (`stalk_realization_of_hreal`).

The stalks do not change under restriction of the parameters. So the last two statements hold at all
parameters in `V`, without a smaller neighborhood.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open scoped Matrix TensorProduct

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c l m n : ℕ}
  {w₀ : Fin m → ℤ} {w₁ : Fin n → ℤ}

/-! ### The realization map over the stalks -/

/-- The natural map from the tensor product of the smooth germs at `(s, y)` with the stalk at `s` of
the image of `A` over the polynomials to the free module over the smooth germs. It is induced by the
inclusion of the image in the free module, so it sends `a ⊗ v` to the vector with the entries
`a * vᵢ` (`stalkComparison_tmul`). Its image is the stalk of the smooth image
(`range_stalkComparison`), and as a map to this stalk it is the realization map of the paper. -/
def stalkComparison (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    SmoothGerm ((s : E), y) ⊗[PolyGerm (s : E) c] polyImageAt A s →ₗ[SmoothGerm ((s : E), y)]
      (Fin m → SmoothGerm ((s : E), y)) :=
  (TensorProduct.piScalarRight (PolyGerm (s : E) c) (SmoothGerm ((s : E), y))
    (SmoothGerm ((s : E), y)) (Fin m)).toLinearMap ∘ₗ (polyImageAt A s).subtype.baseChange _

theorem stalkComparison_tmul (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c)
    (a : SmoothGerm ((s : E), y)) (v : polyImageAt A s) (i : Fin m) :
    stalkComparison A s y (a ⊗ₜ v) i = a * valueGerm (s : E) y (v.1 i) := by
  refine (congrFun (TensorProduct.piScalarRightHom_tmul (PolyGerm (s : E) c)
    (SmoothGerm ((s : E), y)) (SmoothGerm ((s : E), y)) (Fin m) a v.1) i).trans ?_
  rw [Algebra.smul_def, mul_comm, algebraMap_polyGerm]

/-- The surjection onto the stalk of the image that is given by the columns of the matrix. -/
private def toPolyImage (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) :
    (Fin n → PolyGerm (s : E) c) →ₗ[PolyGerm (s : E) c] polyImageAt A s :=
  (A.map (toPolyGerm s)).mulVecLin.rangeRestrict

private theorem toPolyImage_surjective (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) :
    Function.Surjective (toPolyImage A s) :=
  (A.map (toPolyGerm s)).mulVecLin.surjective_rangeRestrict

private theorem stalkComparison_baseChangeMap (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V)
    (y : Coord c) (z : Fin n → SmoothGerm ((s : E), y)) :
    stalkComparison A s y (baseChangeMap _ (toPolyImage A s) z) = A.map (toGerm s y) *ᵥ z := by
  ext1 a
  have column (b : Fin n) : (toPolyImage A s (Pi.single b 1)).1 a = toPolyGerm s (A a b) :=
    congrFun (Matrix.mulVec_single_one _ b) a
  rw [baseChangeMap_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [stalkComparison_tmul, column, valueGerm_toPolyGerm, mul_comm]
  rfl

/-- The image of the natural map over the stalks is the stalk at `(s, y)` of the image of `A` over
the smooth functions. -/
theorem range_stalkComparison (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    LinearMap.range (stalkComparison A s y) = imageAt A s y := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := baseChangeMap_surjective _ (toPolyImage_surjective A s) t
    exact ⟨z, (stalkComparison_baseChangeMap A s y z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, stalkComparison_baseChangeMap A s y z⟩

/-- If the natural map over the stalks is injective, then it is an isomorphism of the tensor product
with the stalk of the smooth image. -/
def stalkRealizationEquiv {A : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} {y : Coord c}
    (h : Function.Injective (stalkComparison A s y)) :
    SmoothGerm ((s : E), y) ⊗[PolyGerm (s : E) c] polyImageAt A s ≃ₗ[SmoothGerm ((s : E), y)]
      imageAt A s y :=
  (LinearEquiv.ofInjective _ h).trans (.ofEq _ _ (range_stalkComparison A s y))

theorem coe_stalkRealizationEquiv {A : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} {y : Coord c}
    (h : Function.Injective (stalkComparison A s y))
    (t : SmoothGerm ((s : E), y) ⊗[PolyGerm (s : E) c] polyImageAt A s) :
    (stalkRealizationEquiv h t : Fin m → SmoothGerm ((s : E), y)) = stalkComparison A s y t :=
  rfl

/-! ### The kernel of the realization map -/

/-- The groups Tor over the stalk at `s` of the sheaf of polynomials, with the smooth germs at
`(s, y)` as first variable, are modules over the smooth germs. A germ `a` acts by the map that is
induced by the multiplication with `a` on the first variable. -/
instance torPolyGermModule (s : E) (y : Coord c) (i : ℕ) (N : ModuleCat (PolyGerm s c)) :
    Module (SmoothGerm (s, y)) (((Tor (ModuleCat (PolyGerm s c)) i).obj
      (ModuleCat.of (PolyGerm s c) (SmoothGerm (s, y)))).obj N) :=
  torModule (SmoothGerm (s, y)) i N

instance torPolyGermIsScalarTower (s : E) (y : Coord c) (i : ℕ) (N : ModuleCat (PolyGerm s c)) :
    IsScalarTower (PolyGerm s c) (SmoothGerm (s, y)) (((Tor (ModuleCat (PolyGerm s c)) i).obj
      (ModuleCat.of (PolyGerm s c) (SmoothGerm (s, y)))).obj N) :=
  isScalarTower_torModule (SmoothGerm (s, y)) i N

/-- **The kernel of the realization map** (the remark after Proposition 6.7 of the paper). For every
polynomial matrix `A` the kernel of the natural map from the tensor product of the smooth germs at
`(s, y)` with the stalk of the image of `A` is isomorphic, as a module over the smooth germs, to
`Tor₁` of the smooth germs and the stalk of the cokernel of `A`, over the stalk at `s` of the sheaf
of polynomials. The isomorphism is the inverse of the connecting map `torConnecting` of the exact
sequence of the image, the free module and the cokernel (`coe_kerStalkComparisonEquiv_symm`). -/
def kerStalkComparisonEquiv (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V) (y : Coord c) :
    LinearMap.ker (stalkComparison A s y) ≃ₗ[SmoothGerm ((s : E), y)]
      ((Tor (ModuleCat (PolyGerm (s : E) c)) 1).obj
        (ModuleCat.of (PolyGerm (s : E) c) (SmoothGerm ((s : E), y)))).obj
          (ModuleCat.of (PolyGerm (s : E) c) ((Fin m → PolyGerm (s : E) c) ⧸ polyImageAt A s)) :=
  (LinearEquiv.ofEq _ _ (LinearEquiv.ker_comp _ _)).trans
    (torEquivKer (polyImageAt A s) (SmoothGerm ((s : E), y))).symm

/-- The inverse of the isomorphism `kerStalkComparisonEquiv` is given by the connecting map. -/
theorem coe_kerStalkComparisonEquiv_symm (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V)
    (y : Coord c) (t : ((Tor (ModuleCat (PolyGerm (s : E) c)) 1).obj
      (ModuleCat.of (PolyGerm (s : E) c) (SmoothGerm ((s : E), y)))).obj
        (ModuleCat.of (PolyGerm (s : E) c) ((Fin m → PolyGerm (s : E) c) ⧸ polyImageAt A s))) :
    ((kerStalkComparisonEquiv A s y).symm t :
      SmoothGerm ((s : E), y) ⊗[PolyGerm (s : E) c] polyImageAt A s) =
        (torConnecting (polyImageAt A s)
          (ModuleCat.of (PolyGerm (s : E) c) (SmoothGerm ((s : E), y)))).hom t :=
  rfl

/-- The natural map over the stalks is injective if and only if `Tor₁` of the smooth germs and the
stalk of the cokernel of `A` vanishes. -/
theorem stalkComparison_injective_iff (A : Matrix (Fin m) (Fin n) (Poly V c)) (s : V)
    (y : Coord c) :
    Function.Injective (stalkComparison A s y) ↔
      IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) 1).obj
        (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of (PolyGerm (s : E) c)
          ((Fin m → PolyGerm (s : E) c) ⧸ polyImageAt A s))) := by
  rw [ModuleCat.isZero_iff_subsingleton, ← LinearMap.ker_eq_bot,
    ← Submodule.subsingleton_iff_eq_bot]
  exact (kerStalkComparisonEquiv A s y).toEquiv.subsingleton_congr

/-! ### Exactness over the smooth germs and the groups Tor -/

private theorem exact_algebraMap_iff {A : Matrix (Fin l) (Fin m) (Poly V c)}
    {B : Matrix (Fin m) (Fin n) (Poly V c)} {s : V} {y : Coord c} :
    Function.Exact
      ((B.map (toPolyGerm s)).map (algebraMap _ (SmoothGerm ((s : E), y)))).mulVec
      ((A.map (toPolyGerm s)).map (algebraMap _ (SmoothGerm ((s : E), y)))).mulVec ↔
    Function.Exact (B.map (toGerm s y)).mulVec (A.map (toGerm s y)).mulVec := by
  rw [algebraMap_polyGerm, map_valueGerm_toPolyGerm, map_valueGerm_toPolyGerm]

/-- Exactness over the smooth germs at the `i`-th resolving term, `i ≥ 1`, gives the vanishing of
`Torᵢ` of the smooth germs and the stalk of the cokernel. -/
private theorem isZero_tor_cokernel {K : GradedComplex V c} {s : V} (ex : K.StalkExact s)
    {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) {y : Coord c} {i : ℕ}
    (h : Function.Exact ((K.d (i + 1)).map (toGerm s y)).mulVec
      ((K.d i).map (toGerm s y)).mulVec) :
    IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) (i + 1)).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of (PolyGerm (s : E) c)
        ((Fin m → PolyGerm (s : E) c) ⧸ polyImageAt A s))) := by
  obtain ⟨e₀, e₁, -, -, entry⟩ := st
  obtain rfl : A = (K.d 0).submatrix e₀ e₁ := Matrix.ext fun a b ↦ (entry a b).symm
  let D (j : ℕ) := (K.d j).map (toPolyGerm s)
  let e := Submodule.Quotient.equiv _ _ _ (map_range_mulVecLin_submatrix (D 0) e₀ e₁)
  exact ((isZero_tor_iff_of_presentation D ex (Submodule.mkQ_surjective _)
    (LinearMap.exact_map_mkQ_range _) (SmoothGerm ((s : E), y))).mpr
      (exact_algebraMap_iff.mpr h)).of_iso (((Tor _ _).obj _).mapIso e.toModuleIso).symm

/-- Exactness over the smooth germs at the term of index `i + 1`, `i ≥ 1`, gives the vanishing of
`Torᵢ` of the smooth germs and the stalk of the image. -/
private theorem isZero_tor_image {K : GradedComplex V c} {s : V} (ex : K.StalkExact s)
    {A : Matrix (Fin m) (Fin n) (Poly V c)} (st : K.StartsWith w₀ w₁ A) {y : Coord c} {i : ℕ}
    (h : Function.Exact ((K.d (i + 2)).map (toGerm s y)).mulVec
      ((K.d (i + 1)).map (toGerm s y)).mulVec) :
    IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) (i + 1)).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
        (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt A s))) := by
  obtain ⟨e₀, e₁, -, -, entry⟩ := st
  obtain rfl : A = (K.d 0).submatrix e₀ e₁ := Matrix.ext fun a b ↦ (entry a b).symm
  let D (j : ℕ) := (K.d j).map (toPolyGerm s)
  let e := rangeSubmatrixEquiv (D 0) e₀ e₁
  exact (isZero_tor_of_exact D ex _ (exact_algebraMap_iff.mpr h)).of_iso
    (((Tor _ _).obj _).mapIso e.toModuleIso).symm

private theorem startsWith_self (K : GradedComplex V c) :
    K.StartsWith (K.weight 0) (K.weight 1) (K.d 0) :=
  ⟨.refl _, .refl _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-! ### Theorem 5.3 -/

/-- **Exactness over the smooth germs and Tor over the stalks.** Let `K` be a finite graded
resolution over the polynomials with smooth coefficients, and let `(s, y)` be a point of the tube.
The complex `K` is exact over the smooth germs at `(s, y)` if and only if, over the stalk at `s` of
the sheaf of polynomials, the natural map from the tensor product of the smooth germs with the
stalk of the polynomial image is injective and the positive groups Tor of the smooth germs and this
stalk vanish. -/
theorem GradedComplex.smoothExact_iff_stalk (K : GradedComplex V c) (ex : K.PolynomialExact)
    (s : V) (y : Coord c) :
    K.SmoothExact s y ↔ Function.Injective (stalkComparison (K.d 0) s y) ∧
      ∀ i, 0 < i → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
        (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
          (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt (K.d 0) s))) := by
  have exact := ex.stalkExact s
  rw [stalkComparison_injective_iff]
  constructor
  · refine fun h ↦ ⟨isZero_tor_cokernel exact (startsWith_self K) (h 0), fun i hi ↦ ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact isZero_tor_image exact (startsWith_self K) (h (j + 1))
  · rintro ⟨h₀, h⟩ i
    refine exact_algebraMap_iff.mp ?_
    cases i with
    | zero =>
      exact (isZero_tor_iff_of_presentation (fun j ↦ (K.d j).map (toPolyGerm s)) exact
        (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range _)
        (SmoothGerm ((s : E), y))).mp h₀
    | succ i =>
      exact (isZero_tor_iff_of_presentation (rank := fun j ↦ K.rank (j + 1))
        (fun j ↦ (K.d (j + 1)).map (toPolyGerm s)) (fun j ↦ exact (j + 1))
        (toPolyImage_surjective (K.d 0) s) (exact_rangeRestrict (exact 0))
        (SmoothGerm ((s : E), y))).mp (h (i + 1) i.succ_pos)

/-- **Tor-independence over the stalks at a point.** Let `K` be a finite graded resolution over the
polynomials with smooth coefficients that is exact over the smooth germs at the point `(s, y)`.
Then, over the stalk at `s` of the sheaf of polynomials, the stalk of the smooth image is the tensor
product of the smooth germs with the stalk of the polynomial image, and the positive groups Tor of
the smooth germs and this stalk vanish. -/
theorem GradedComplex.stalk_torIndependent_of_smoothExact (K : GradedComplex V c)
    (ex : K.PolynomialExact) (s : V) (y : Coord c) (h : K.SmoothExact s y) :
    Function.Injective (stalkComparison (K.d 0) s y) ∧
      LinearMap.range (stalkComparison (K.d 0) s y) = imageAt (K.d 0) s y ∧
      ∀ i, 0 < i → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
        (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
          (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt (K.d 0) s))) :=
  have independent := (K.smoothExact_iff_stalk ex s y).mp h
  ⟨independent.1, range_stalkComparison _ s y, independent.2⟩

/-- **Tor-independence over the stalks of the sheaf of polynomials** (the second assertion of
Theorem 5.3 of the paper; the equivalence is `GradedComplex.locallyPerfect_tfae`). Let `K` be a
finite graded resolution over the polynomials with smooth coefficients on `V`, and let the smooth
image of its first matrix be locally perfect at the point `(s₀, 0)` of the zero section. Then `s₀`
has an open neighborhood `V'` such that at all points `(s, y)` with `s` in `V'`, over the stalk at
`s` of the sheaf of polynomials:

* the natural map from the tensor product of the smooth germs at `(s, y)` with the stalk of the
  polynomial image is injective, and its image is the stalk of the smooth image;
* the positive groups Tor of the smooth germs at `(s, y)` and the stalk of the polynomial image
  vanish. -/
theorem GradedComplex.stalk_torIndependent_of_locallyPerfect [FiniteDimensional ℝ E]
    (K : GradedComplex V c) (ex : K.PolynomialExact) (s₀ : V)
    (h : LocallyPerfect (K.d 0) s₀ 0) :
    ∃ V' : Opens E, (s₀ : E) ∈ V' ∧ ∀ (s : V) (y : Coord c), (s : E) ∈ V' →
      Function.Injective (stalkComparison (K.d 0) s y) ∧
      LinearMap.range (stalkComparison (K.d 0) s y) = imageAt (K.d 0) s y ∧
      ∀ i, 0 < i → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
        (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
          (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt (K.d 0) s))) := by
  obtain ⟨V', hs, smooth⟩ := ((K.locallyPerfect_tfae ex s₀).out 1 3).mp h
  exact ⟨V', hs, fun s y hy ↦ K.stalk_torIndependent_of_smoothExact ex s y (smooth s y hy)⟩

/-- **Local perfection in terms of the stalks.** Let `K` be a finite graded resolution over the
polynomials with smooth coefficients on `V`. The smooth image of its first matrix is locally perfect
at the point `(s₀, 0)` of the zero section if and only if `s₀` has an open neighborhood `V'` such
that at all points `(s, y)` with `s` in `V'`, over the stalk at `s` of the sheaf of polynomials, the
natural map from the tensor product of the smooth germs with the stalk of the polynomial image is
injective and the positive groups Tor of the smooth germs and this stalk vanish. -/
theorem GradedComplex.locallyPerfect_iff_stalk [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : K.PolynomialExact) (s₀ : V) :
    LocallyPerfect (K.d 0) s₀ 0 ↔
      ∃ V' : Opens E, (s₀ : E) ∈ V' ∧ ∀ (s : V) (y : Coord c), (s : E) ∈ V' →
        Function.Injective (stalkComparison (K.d 0) s y) ∧
        ∀ i, 0 < i → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
          (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
            (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt (K.d 0) s))) := by
  refine ((K.locallyPerfect_tfae ex s₀).out 1 3).trans ?_
  simp only [K.smoothExact_iff_stalk ex]

/-- In `GradedComplex.locallyPerfect_iff_stalk` it suffices that the two conditions hold at the
points of a product neighborhood of `(s₀, 0)`, as in Theorem 5.3 of the paper. -/
theorem GradedComplex.locallyPerfect_iff_stalk_ball [FiniteDimensional ℝ E]
    (K : GradedComplex V c) (ex : K.PolynomialExact) (s₀ : V) :
    LocallyPerfect (K.d 0) s₀ 0 ↔
      ∃ (V' : Opens E) (ε : ℝ), (s₀ : E) ∈ V' ∧ 0 < ε ∧
        ∀ (s : V) (y : Coord c), (s : E) ∈ V' → ‖y‖ < ε →
          Function.Injective (stalkComparison (K.d 0) s y) ∧
          ∀ i, 0 < i → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
            (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
              (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt (K.d 0) s))) := by
  refine ((K.locallyPerfect_tfae ex s₀).out 1 2).trans ?_
  simp only [K.smoothExact_iff_stalk ex]

/-! ### Proposition 6.7 -/

/-- **Tor over the stalks in the upper resolving degrees** (the vanishing of Tor in Proposition 6.7
of the paper; for the ranks and the exactness over the smooth germs see
`GradedComplex.constantSphereRank_upper` and `GradedComplex.smoothExact_upper`), for the first
matrix `A` of a fibrewise exact homogeneous complex over `V`. At every point `(s, y)` of the tube
over `V`, over the stalk at `s` of the sheaf of polynomials:

* `Torᵢ` of the smooth germs at `(s, y)` and the stalk of the cokernel of `A` vanishes for `i ≥ 1`,
  `i ≥ c - 1`;
* `Torᵢ` of the smooth germs at `(s, y)` and the stalk of the image of `A` vanishes for `i ≥ 1`,
  `i ≥ c - 2`. -/
theorem GradedComplex.stalk_isZero_tor_upper [FiniteDimensional ℝ E] (K : GradedComplex V c)
    (ex : ∀ s, K.FibreExact s) {A : Matrix (Fin m) (Fin n) (Poly V c)}
    (st : K.StartsWith w₀ w₁ A) (s : V) (y : Coord c) :
    (∀ i, 1 ≤ i → c ≤ i + 1 → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of (PolyGerm (s : E) c)
        ((Fin m → PolyGerm (s : E) c) ⧸ polyImageAt A s)))) ∧
    ∀ i, 1 ≤ i → c ≤ i + 2 → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
        (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt A s))) := by
  have exact := (K.polynomialExact ex).stalkExact s
  refine ⟨fun i h1 hi ↦ ?_, fun i h1 hi ↦ ?_⟩ <;> obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  · exact isZero_tor_cokernel exact st (K.smoothExact_upper ex (by lia) s y)
  · exact isZero_tor_image exact st (K.smoothExact_upper ex (by lia) s y)

/-- **Tor over the stalks in the upper resolving degrees** (the vanishing of Tor in Proposition 6.7
of the paper; for the ranks and the exactness over the smooth germs see
`GradedComplex.constantSphereRank_upper` and `GradedComplex.smoothExact_upper`), without reference
to a resolution. Let `A` be a homogeneous matrix of polynomials in `c ≥ 1` normal variables with
smooth coefficients on `V`, and assume (H-real). At every point `(s, y)` of the tube over `V`, over
the stalk at `s` of the sheaf of polynomials:

* `Torᵢ` of the smooth germs at `(s, y)` and the stalk of the cokernel of `A` vanishes for `i ≥ 1`,
  `i ≥ c - 1`;
* `Torᵢ` of the smooth germs at `(s, y)` and the stalk of the image of `A` vanishes for `i ≥ 1`,
  `i ≥ c - 2`. -/
theorem stalk_isZero_tor_of_hreal [FiniteDimensional ℝ E] (hc : 1 ≤ c)
    (A : Matrix (Fin m) (Fin n) (Poly V c)) (hA : Homogeneous w₀ w₁ A) (h : HReal w₁ A) (s : V)
    (y : Coord c) :
    (∀ i, 1 ≤ i → c ≤ i + 1 → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj (ModuleCat.of (PolyGerm (s : E) c)
        ((Fin m → PolyGerm (s : E) c) ⧸ polyImageAt A s)))) ∧
    ∀ i, 1 ≤ i → c ≤ i + 2 → IsZero (((Tor (ModuleCat (PolyGerm (s : E) c)) i).obj
      (ModuleCat.of _ (SmoothGerm ((s : E), y)))).obj
        (ModuleCat.of (PolyGerm (s : E) c) (polyImageAt A s))) := by
  obtain ⟨V', le, hs, K, st, -, -, ex⟩ := relative_graded_resolution hc A hA h s
  have := K.stalk_isZero_tor_upper ex st ⟨s, hs⟩ y
  rwa [polyImageAt_shrink] at this

/-! ### Theorem 7.2 -/

/-- **Realization over the stalks of the sheaf of polynomials in normal codimension at most three**
(the natural map in Theorem 7.2 of the paper; for the other assertions see
`normal_model_realization`). Let `A` be a homogeneous matrix of polynomials in `1 ≤ c ≤ 3` normal
variables with smooth coefficients on `V`, and assume (H-real). At every point `(s, y)` of the tube
over `V` the natural map from the tensor product, over the stalk at `s` of the sheaf of polynomials,
of the smooth germs at `(s, y)` with the stalk of the polynomial image of `A` is injective, and its
image is the stalk of the smooth image of `A`. So it is an isomorphism onto this stalk
(`stalkRealizationEquiv`). -/
theorem stalk_realization_of_hreal [FiniteDimensional ℝ E] (hc : 1 ≤ c) (hc' : c ≤ 3)
    (A : Matrix (Fin m) (Fin n) (Poly V c)) (hA : Homogeneous w₀ w₁ A) (h : HReal w₁ A) (s : V)
    (y : Coord c) :
    Function.Injective (stalkComparison A s y) ∧
      LinearMap.range (stalkComparison A s y) = imageAt A s y := by
  obtain ⟨V', le, hs, K, st, -, -, ex⟩ := relative_graded_resolution hc A hA h s
  have := isZero_tor_cokernel ((K.polynomialExact ex).stalkExact ⟨s, hs⟩) st
    (GradedComplex.smoothExact hc' K ex ⟨s, hs⟩ y 0)
  rw [polyImageAt_shrink] at this
  exact ⟨(stalkComparison_injective_iff A s y).mpr this, range_stalkComparison A s y⟩

end Resolution
