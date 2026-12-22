module

public import Submersion.PowerIdeal.Graded.Detection

/-!
# The local syzygy lower bound and the nonzero Tor object

Take a basis of the critical kernel and lift it to polynomial syzygies.
Any finite family containing those germ syzygies gives a spanning family
for that basis after fourth-component jet detection.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

open Module

private theorem size_of_span {M : Type} [AddCommGroup M] [Module ℝ M]
    [FiniteDimensional ℝ M] {N q : ℕ} {v : Fin N → M} (li : LinearIndependent ℝ v)
    (w : Fin q → M) (gen : ∀ i, ∃ c : Fin q → ℝ, v i = ∑ j, c j • w j) :
    N ≤ q := by
  let W := Submodule.span ℝ (Set.range w)
  have h (i) : v i ∈ W := by
    obtain ⟨c, e⟩ := gen i
    exact (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c, e.symm⟩
  let u (i) : W := ⟨v i, h i⟩
  have a : LinearIndependent ℝ u := LinearIndependent.of_comp W.subtype li
  have b : finrank ℝ W ≤ Fintype.card (Fin q) := finrank_range_le_card w
  simpa using a.fintype_card_le_finrank.trans b

theorem local_lower (n : ℕ) : Lower n := by
  let N := order n
  have hn : 2 ≤ N := Nat.le_add_left 2 n
  let K := LinearMap.ker (lefschetz N (N-1) N)
  let basis := finBasisOfFinrankEq ℝ K (kernel_dimension hn)
  let v (j : Fin N) := (basis j).val
  have lin : LinearIndependent ℝ v := basis.linearIndependent.map' K.subtype K.ker_subtype
  have ker (j) : lefschetz (order n) (order n - 1) (order n) (v j) = 0 :=
    (basis j).property
  choose b rel last using fun j ↦ syzygy n (v j) (ker j)
  let ρ := germ (𝓝 (center n))
  refine ⟨fun j i ↦ ρ (b j i), ?_, ?_⟩
  · intro j
    simpa only [localRow, ρ, map_sum, map_mul, map_zero] using congrArg ρ (rel j)
  · intro q c syz generated
    choose f hf using fun i l ↦ germ_surjective (𝓝 (center n)) (c i l)
    have lift (l) : liftAt n (fun i ↦ f i l) := by
      unfold liftAt
      simp only [hf]
      exact syz l
    apply size_of_span lin (fun l ↦ detect n (f (Fin.last 3) l))
    intro j
    obtain ⟨h, e⟩ := generated j
    choose g hg using fun l ↦ germ_surjective (𝓝 (center n)) (h l)
    have eq : ρ (polynomial (center n) (v j)) =
        ρ (∑ l, f (Fin.last 3) l * g l) := by
      rw [← last j]
      simp only [ρ, map_sum, map_mul, hf, hg]
      exact e _
    have det : detect n (polynomial (center n) (v j)) =
        detect n (∑ l, f (Fin.last 3) l * g l) :=
      congrArg (readPiece (order n) (order n-1)) (taylor_germ eq)
    refine ⟨fun l ↦ (g l).val (center n), ?_⟩
    rw [detect_polynomial, detect_sum] at det
    exact det.trans (Finset.sum_congr rfl fun l _ ↦ detect_product n _ (lift l) (g l))

theorem unbounded_syzygies :
    ∃ u : Label → Fin 4 → Ring, Unbounded u ∧ ∀ j i, HasCompactSupport (u j i).val :=
  unbounded_of_lower local_lower

theorem tensor_witness :
    letI := (projection Space ℝ).toAlgebra
    ∃ b : Fin 4 → Smooth (Space × ℝ), rowTensor (projection Space ℝ) row b ≠ 0 ∧
      multiply (projection Space ℝ) ideal (rowTensor (projection Space ℝ) row b) = 0 ∧
      ∀ y : ℝ, evaluate Space ℝ ideal y (rowTensor (projection Space ℝ) row b) = 0 :=
  witness_of_lower local_lower

theorem power_ideal_tor : Nontrivial (quotientTor (projection Space ℝ) ideal) :=
  tor_of_lower local_lower

/-- The specific closed ideal in the higher-dimensional construction
fails the tensor injectivity test for the coordinate projection. -/
theorem closed_nonflat :
    @IsClosed Ring smoothTopology (ideal : Set Ring) ∧
    Nontrivial (quotientTor (projection Space ℝ) ideal) :=
  ⟨closed, power_ideal_tor⟩

end Submersion.PowerIdeal.Graded
