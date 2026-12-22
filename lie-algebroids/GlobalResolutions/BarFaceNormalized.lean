module

public import GlobalResolutions.BarFaceSimplex
public import GlobalResolutions.Degeneracy
public import GlobalResolutions.RawOuterFaces

@[expose] public section

/-!
# Normalized zero extensions of face values

The auxiliary cochain on a standard simplex is determined by its values
on the injective simplices. Setting its other values to zero gives a
normalized cochain. The full differential and signed products preserve
this normalization before any grading assumptions on the ring.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Raw.Cochain.Normalized

open GlobalResolutions.Prism

variable {X : SSet} {R : Type*} [Ring R] {x y : Cochain X R}

theorem zero : (0 : Cochain X R).Normalized := fun _ _ _ => rfl

theorem add (hx : x.Normalized) (hy : y.Normalized) : (x + y).Normalized := by
  intro n i σ
  rw [add_val, hx, hy, zero_add]

theorem sub (hx : x.Normalized) (hy : y.Normalized) : (x - y).Normalized := by
  intro n i σ
  rw [sub_val, hx, hy, sub_zero]

theorem neg (hx : x.Normalized) : (-x).Normalized := by
  intro n i σ
  rw [neg_val, hx, neg_zero]

theorem zsmul (hx : x.Normalized) (z : ℤ) : (z • x).Normalized := by
  intro n i σ
  rw [smul_val, hx, smul_zero]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → Cochain X R)
    (hf : ∀ i ∈ s, (f i).Normalized) : (∑ i ∈ s, f i).Normalized := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Each split of a degenerate simplex has a degenerate factor. -/
theorem signedProduct (hx : x.Normalized) (hy : y.Normalized) (m : ℤ) :
    (Raw.signedProduct m x y).Normalized := by
  intro n i σ
  apply splits_eq_zero
  intro p q h
  exact cochainProduct_normalized (m - p) AddMonoidHom.mul (x.val p) (y.val q) h
    (hx.component p) (hy.component q) i σ

private theorem omit_first (hx : x.Normalized) {n : ℕ} (i : Fin (n + 1)) (σ : X _⦋n⦌) :
    x.val n (slice 1 n (by omega) (X.σ i σ)) = if i = 0 then x.val n σ else 0 := by
  by_cases h : i = 0
  · subst i
    rw [slice_after_degeneracy (k := 0) (m := n) 0 (by simp) (by omega), slice_full,
      ite_eq_left rfl]
  rw [ite_eq_right h]
  cases n with
  | zero => exact False.elim (h (Fin.eq_zero _))
  | succ n =>
    have hi : i.val = 1 + (i.pred h).val := by
      have hpos : i.val ≠ 0 := fun he => h (Fin.ext he)
      rw [Fin.val_pred]
      omega
    rw [slice_crossing_degeneracy i (i.pred h) hi (by omega), hx]

private theorem omit_last (hx : x.Normalized) {n : ℕ} (i : Fin (n + 1)) (σ : X _⦋n⦌) :
    x.val n (slice 0 n (by omega) (X.σ i σ)) = if i = Fin.last n then x.val n σ else 0 := by
  by_cases h : i = Fin.last n
  · subst i
    rw [slice_before_degeneracy (k := 0) (m := n) (Fin.last n) (by simp), slice_full,
      ite_eq_left rfl]
  rw [ite_eq_right h]
  cases n with
  | zero => exact False.elim (h (Fin.eq_zero i))
  | succ n =>
    rw [slice_crossing_degeneracy (k := 0) i (i.castPred h) (by simp) (by omega), hx]

/-- The two outer faces cancel the inner boundary terms. On a constant edge they
cancel each other. -/
theorem full (hx : x.Normalized) : (Raw.full x).Normalized := by
  intro n i σ
  change (∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • x.val n (X.δ j (X.σ i σ))) = 0
  rw [signs_at_outer_faces 0]
  simpa only [cochainProduct, AddMonoidHom.mul_apply, one_mul, mul_one, zero_mul,
    koszul_zero, one_smul, hx.omit_first, hx.omit_last] using
    innerCochain_unit_cancel 0 (x.val n) (hx.component n) i σ

end GlobalResolutions.Raw.Cochain.Normalized

namespace GlobalResolutions.Kernel.Bar.Face

open GlobalResolutions.Raw

variable {p : ℕ} {R : Type*} [Ring R]

/-- The extension of face data by zero vanishes on all degeneracies. -/
theorem onFaces_normalized (v : ∀ {q : ℕ}, Face p q → R) : (onFaces v).Normalized := by
  intro n i σ
  have h := (Δ[p] : SSet.{0}).σ_mem_degenerate i σ
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono] at h
  simp only [onFaces, dite_eq_right h]

/-- Equality on the injective faces suffices for normalized cochains. -/
theorem ext_normalized {x y : Cochain (Δ[p] : SSet.{0}) R}
    (hx : x.Normalized) (hy : y.Normalized)
    (h : ∀ (q : ℕ) (e : Face p q), x.val q e.simplex = y.val q e.simplex) : x = y := by
  ext q σ
  by_cases hσ : StrictMono σ
  · let e : Face p q := ⟨OrderEmbedding.ofStrictMono σ hσ⟩
    have he : e.simplex = σ := SSet.stdSimplex.ext _ _ (fun _ => rfl)
    exact he ▸ h q e
  · have hd : σ ∈ (Δ[p] : SSet.{0}).degenerate q := by
      rwa [SSet.mem_degenerate_iff_notMem_nonDegenerate,
        SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
    cases q with
    | zero => simp at hd
    | succ q =>
      rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hd
      obtain ⟨i, t, rfl⟩ := hd
      rw [hx, hy]

end GlobalResolutions.Kernel.Bar.Face
