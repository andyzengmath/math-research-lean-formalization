module

public import KernelKZero.RelativeClasses
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Finite powers of an algebra with approximations of finite rank

Let `e` be a minimal idempotent of a complex algebra `D`, and suppose that every square matrix over
`D` is the sum of a matrix of finite rank and of a quasi-regular matrix. Let `ι` be a finite set.
Then the algebra `ι → D` has the same properties for the family of the functions `Pi.single i e`,
which have the value `e` at `i` and vanish at the other points. The classes of these functions are a
basis of the group `K_{ℂ,0}(ι → D)` (`sum_zsmul_single_bijective`).
-/

@[expose] public section

open BanachK EndpointMatrices KernelJets

namespace KernelKZero

section Approximation

variable {D : Type*} [NonUnitalRing D] [Module ℂ D] {ι : Type*} [DecidableEq ι] {e : D}

/-- If `e` is a minimal idempotent of `D`, then the functions `Pi.single i e` are a family of
minimal idempotents of `ι → D`. -/
theorem isMinimalFamily_single (he : IsMinimalFamily fun _ : Unit ↦ e) :
    IsMinimalFamily fun i : ι ↦ (Pi.single i e : ι → D) where
  idem i := by rw [IsIdempotentElem, ← Pi.single_mul, (he.idem ()).eq]
  ne_zero i h := he.ne_zero () (by simpa using congrFun h i)
  corner i x := by
    obtain ⟨c, hc⟩ := he.corner () (x i)
    exact ⟨c, by rw [← Pi.single_mul_left, ← Pi.single_mul, hc, Pi.single_smul]⟩
  ortho {i j} hij x := by
    rw [← Pi.single_mul_left, ← Pi.single_mul_left, Pi.single_eq_of_ne hij, mul_zero,
      Pi.single_zero]

theorem single_mem_finiteRank {x : D} (hx : x ∈ finiteRank fun _ : Unit ↦ e) (i : ι) :
    (Pi.single i x : ι → D) ∈ finiteRank fun i : ι ↦ (Pi.single i e : ι → D) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨-, y, z, rfl⟩ := hx
    exact Submodule.subset_span ⟨i, Pi.single i y, Pi.single i z, by
      rw [Pi.single_mul, Pi.single_mul]⟩
  | zero => rw [Pi.single_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Pi.single_add]; exact add_mem hx hy
  | smul c x _ hx => rw [Pi.single_smul]; exact Submodule.smul_mem _ c hx

/-- Let `e` be an element of `D`, and let `ι` be a finite set. If every square matrix over `D` is
the sum of a matrix over the span of the products `x * e * y` and of a quasi-regular matrix, then
`ι → D` has the same property for the family of the functions `Pi.single i e`. -/
theorem hasFiniteRankApproximation_single [Fintype ι]
    (h : HasFiniteRankApproximation fun _ : Unit ↦ e) :
    HasFiniteRankApproximation fun i : ι ↦ (Pi.single i e : ι → D) := by
  intro n T
  let π (i : ι) : Matrix (Fin n) (Fin n) (ι → D) →ₙ+* Matrix (Fin n) (Fin n) D :=
    matrixHom (Pi.evalNonUnitalRingHom (fun _ ↦ D) i)
  choose G hG hS using fun i ↦ h n (π i T)
  choose S hS₁ hS₂ using fun i ↦ isQuasiregular_iff.1 (hS i)
  let G' : Matrix (Fin n) (Fin n) (ι → D) := .of fun k j i ↦ G i k j
  let S' : Matrix (Fin n) (Fin n) (ι → D) := .of fun k j i ↦ S i k j
  have hT (i : ι) : π i (T - G') = π i T - G i := map_sub (π i) T G'
  have hS' (i : ι) : π i S' = S i := rfl
  refine ⟨G', fun k j ↦ ?_, isQuasiregular_iff.2 ⟨S', ?_, ?_⟩⟩
  · rw [← Finset.univ_sum_single (G' k j)]
    exact sum_mem fun i _ ↦ single_mem_finiteRank (hG i k j) i
  · refine Matrix.ext fun k j ↦ funext fun i ↦ ?_
    have h₁ : π i (S' + (T - G') + (T - G') * S') = 0 := by
      rw [map_add, map_add, map_mul, hT, hS', hS₁]
    exact congrFun (congrFun h₁ k) j
  · refine Matrix.ext fun k j ↦ funext fun i ↦ ?_
    have h₁ : π i ((T - G') + S' + S' * (T - G')) = 0 := by
      rw [map_add, map_add, map_mul, hT, hS', hS₂]
    exact congrFun (congrFun h₁ k) j

end Approximation

section Classes

variable {D : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : D}

/-- The class of zero is zero. -/
theorem relCls_zero : relCls (0 : D) .zero = 0 := by
  refine Subtype.ext ((KZero.cls_eq_of_equiv _ .zero ?_).trans (cls_zero (m := Fin 1)))
  have h : (Matrix.of fun _ _ : Fin 1 ↦ ((0 : D) : Unitization ℂ D)) = 0 :=
    Matrix.ext fun _ _ ↦ Unitization.inr_zero ℂ
  rw [h]
  exact .refl .zero

/-- Let `ι` be a finite set, let `e` be a minimal idempotent of `D`, and suppose that every square
matrix over `D` is the sum of a matrix of finite rank and of a quasi-regular matrix. Then the
classes of the functions `Pi.single i e` are a basis of the group `K_{ℂ,0}(ι → D)`. -/
theorem sum_zsmul_single_bijective (he : IsMinimalFamily fun _ : Unit ↦ e)
    (h : HasFiniteRankApproximation fun _ : Unit ↦ e) :
    Function.Bijective fun n : ι → ℤ ↦
      ∑ i, n i • relCls (Pi.single i e : ι → D) ((isMinimalFamily_single he).idem i) := by
  constructor
  · intro m n hmn
    funext i
    refine (zsmul_relCls_bijective he h).1 ?_
    let π : (ι → D) →ₙₐ[ℂ] D :=
      { Pi.evalNonUnitalRingHom (fun _ ↦ D) i with map_smul' := fun _ _ ↦ rfl }
    have h₀ (j : ι) : π (Pi.single j e) = (Pi.single j e : ι → D) i := rfl
    have hπ (k : ι → ℤ) : scalarRelMap π
        (∑ j, k j • relCls (Pi.single j e : ι → D) ((isMinimalFamily_single he).idem j)) =
          k i • relCls e (he.idem ()) := by
      have h₁ (j : ι) : IsIdempotentElem (π (Pi.single j e)) :=
        ((isMinimalFamily_single he).idem j).map π
      rw [map_sum, Finset.sum_eq_single i]
      · rw [map_zsmul, scalarRelMap_relCls π _ (h₁ i)]
        exact congrArg (k i • ·) (relCls_congr (by rw [h₀, Pi.single_eq_same]) _ _)
      · intro j _ hj
        have h₂ : π (Pi.single j e) = 0 := by rw [h₀, Pi.single_eq_of_ne hj.symm]
        rw [map_zsmul, scalarRelMap_relCls π _ (h₁ j), relCls_congr h₂ _ .zero, relCls_zero,
          smul_zero]
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi
    exact (hπ m).symm.trans ((congrArg (scalarRelMap π) hmn).trans (hπ n))
  · intro x
    have hx : x ∈ AddSubgroup.closure (Set.range fun i : ι ↦
        relCls (Pi.single i e : ι → D) ((isMinimalFamily_single he).idem i)) := by
      rw [closure_relCls_eq_top (isMinimalFamily_single he)
        (hasFiniteRankApproximation_single h)]
      exact AddSubgroup.mem_top x
    rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
      Submodule.mem_span_range_iff_exists_fun] at hx
    exact hx

/-- Let `D`, `e` and `ι` be as in `sum_zsmul_single_bijective`. Let `f : E → (ι → D)` be a
homomorphism which induces an isomorphism of the groups `K_{ℂ,0}`, and let `x i` be idempotents with
`f (x i) = Pi.single i e`. Then the classes of the `x i` are a basis of `K_{ℂ,0}(E)`. -/
theorem sum_zsmul_bijective_of_scalarRelMap {E : Type*} [NonUnitalRing E] [Module ℂ E]
    [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] (he : IsMinimalFamily fun _ : Unit ↦ e)
    (h : HasFiniteRankApproximation fun _ : Unit ↦ e) {f : E →ₙₐ[ℂ] (ι → D)}
    (hf : Function.Bijective (scalarRelMap f)) {x : ι → E} (hx : ∀ i, IsIdempotentElem (x i))
    (hfx : ∀ i, f (x i) = Pi.single i e) :
    Function.Bijective fun n : ι → ℤ ↦ ∑ i, n i • relCls (x i) (hx i) := by
  refine (Function.Bijective.of_comp_iff' hf _).1 ?_
  convert sum_zsmul_single_bijective (ι := ι) he h using 1
  funext n
  rw [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, scalarRelMap_relCls f (hx i) ((hx i).map f)]
  exact congrArg (n i • ·) (relCls_congr (hfx i) _ _)

end Classes

end KernelKZero
