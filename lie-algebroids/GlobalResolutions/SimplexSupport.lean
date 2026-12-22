module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic

@[expose] public section

/-!
# Affine faces in barycentric coordinates

The vertices in `S` span an affine space. A form restricts to zero on that
space when it vanishes at its points on tuples of its tangent vectors.
Moving coordinate `i` to vertex `j` retracts the face onto the subface
obtained by deleting `i`.
-/

noncomputable section

namespace GlobalResolutions.Poly

variable {ι : Type} {S T : Finset ι} {x v : ι → ℝ}

section

variable [Fintype ι]

/-- Barycentric coordinates on the affine span of the face with vertices `S`. -/
def Point (S : Finset ι) (x : ι → ℝ) : Prop :=
  (∑ i, x i) = 1 ∧ ∀ i, i ∉ S → x i = 0

/-- A vector in the direction space of the affine face. -/
def Tangent (S : Finset ι) (v : ι → ℝ) : Prop :=
  (∑ i, v i) = 0 ∧ ∀ i, i ∉ S → v i = 0

theorem Point.mono (hx : Point S x) (h : S ⊆ T) : Point T x :=
  ⟨hx.1, fun i hi => hx.2 i (fun hiS => hi (h hiS))⟩

theorem Tangent.mono (hv : Tangent S v) (h : S ⊆ T) : Tangent T v :=
  ⟨hv.1, fun i hi => hv.2 i (fun hiS => hi (h hiS))⟩

theorem Point.sum (hx : Point S x) : ∑ i ∈ S, x i = 1 :=
  (Finset.sum_subset (Finset.subset_univ S) (fun i _ => hx.2 i)).trans hx.1

theorem Tangent.sum (hv : Tangent S v) : ∑ i ∈ S, v i = 0 :=
  (Finset.sum_subset (Finset.subset_univ S) (fun i _ => hv.2 i)).trans hv.1

theorem Point.empty (hx : Point ∅ x) : False := by
  simpa using hx.sum

theorem Point.add_smul (hx : Point S x) (hv : Tangent S v) (s : ℝ) :
    Point S (x + s • v) := by
  constructor
  · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
      hx.1, hv.1, smul_zero, add_zero]
  · intro i hi
    simp [hx.2 i hi, hv.2 i hi]

/-- Vanishing of the restriction of an ambient form to a face. -/
def Vanishes (S : Finset ι) {p : ℕ}
    (ω : (ι → ℝ) → (ι → ℝ) [⋀^Fin p]→L[ℝ] ℝ) : Prop :=
  ∀ x, Point S x → ∀ v : Fin p → ι → ℝ, (∀ i, Tangent S (v i)) → ω x v = 0

theorem Vanishes.mono {p : ℕ} {ω : (ι → ℝ) → (ι → ℝ) [⋀^Fin p]→L[ℝ] ℝ}
    (h : Vanishes S ω) (hST : T ⊆ S) : Vanishes T ω :=
  fun x hx v hv => h x (hx.mono hST) v (fun i => (hv i).mono hST)

end

variable [DecidableEq ι] {i j : ι}

/-- Transfer all of coordinate `i` to coordinate `j`. -/
def move (i j : ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight
      (Pi.single j 1 - Pi.single i 1)

theorem move_apply (i j : ι) (x : ι → ℝ) :
    move i j x = x + x i • (Pi.single j 1 - Pi.single i 1) := rfl

theorem move_eq_of_zero (i j : ι) {x : ι → ℝ} (h : x i = 0) : move i j x = x := by
  rw [move_apply, h, zero_smul, add_zero]

private theorem move_support (hx : ∀ k, k ∉ S → x k = 0) (hij : i ≠ j) (hj : j ∈ S) :
    ∀ k, k ∉ S.erase i → move i j x k = 0 := by
  intro k hk
  by_cases hki : k = i
  · subst k
    simp [move_apply, hij]
  · have hkS : k ∉ S := fun h => hk (Finset.mem_erase.mpr ⟨hki, h⟩)
    have hkj : k ≠ j := fun h => hkS (h.symm ▸ hj)
    simp [move_apply, hki, hkj, hx k hkS]

variable [Fintype ι]

theorem sum_move (i j : ι) (x : ι → ℝ) : ∑ k, move i j x k = ∑ k, x k := by
  simp only [move_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_sub_distrib]
  simp [Pi.single_apply]

theorem Point.move (hx : Point S x) (hij : i ≠ j) (hj : j ∈ S) :
    Point (S.erase i) (move i j x) :=
  ⟨(sum_move i j x).trans hx.1, move_support hx.2 hij hj⟩

theorem Tangent.move (hv : Tangent S v) (hij : i ≠ j) (hj : j ∈ S) :
    Tangent (S.erase i) (move i j v) :=
  ⟨(sum_move i j v).trans hv.1, move_support hv.2 hij hj⟩

end GlobalResolutions.Poly
