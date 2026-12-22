module

public import Submersion.Interval.Assembly.Sums
public import Submersion.Interval.Image

/-!
# Concatenating both factor pairs

The left columns are concatenated and the right operators are stacked.
The resulting product is a sum of two products. At each nonflat point
only two consecutive shells are needed, even at a rank drop.
-/

@[expose] public section

noncomputable section

open Function Set
open scoped ContDiff

namespace Submersion.Interval.Assembly

open Factorization

abbrev Pair (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (d n : ℕ) :=
  Mat d n × Rows H n

variable {d n : ℕ} {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]

def applyPair (Z : Pair H d n) (v : H) (i : Fin d) : ℝ := ∑ j, Z.1 i j * Z.2 j v

structure Represents (X : Rows H d) (Z : Pair H d n) : Prop where
  product : ∀ v i, X i v = applyPair Z v i
  image : ∀ j, ∃ v : H, ∀ i, Z.1 i j = X i v

def stack (Z : Pair H d n × Pair H d n) : Pair H d (n+n) :=
  (fun i ↦ Fin.append (Z.1.1 i) (Z.2.1 i), Fin.append Z.1.2 Z.2.2)

theorem stack_norm (Z : Pair H d n × Pair H d n) : ‖stack Z‖ ≤ ‖Z‖ := by
  have h (Y : Pair H d n) (le : ‖Y‖ ≤ ‖Z‖) :
      (∀ i j, ‖Y.1 i j‖ ≤ ‖Z‖) ∧ ∀ j, ‖Y.2 j‖ ≤ ‖Z‖ := by
    rw [Prod.norm_def, max_le_iff] at le
    exact ⟨fun i j ↦ (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans le.1),
      fun j ↦ (norm_le_pi_norm _ _).trans le.2⟩
  have l := h Z.1 (by rw [Prod.norm_def Z]; exact le_max_left _ _)
  have r := h Z.2 (by rw [Prod.norm_def Z]; exact le_max_right _ _)
  rw [Prod.norm_def (stack Z), max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _), Fin.forall_fin_add]
    simp only [stack, Fin.append_left, Fin.append_right]
    exact ⟨l.1 i, r.1 i⟩
  · rw [Fin.forall_fin_add]
    simp only [stack, Fin.append_left, Fin.append_right]
    exact ⟨l.2, r.2⟩

def stackL : (Pair H d n × Pair H d n) →L[ℝ] Pair H d (n+n) :=
  let L : (Pair H d n × Pair H d n) →ₗ[ℝ] Pair H d (n+n) :=
    { toFun := stack
      map_add' := by
        intro U V
        apply Prod.ext
        · funext i j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [stack, -Fin.natAdd_eq_addNat]
        · funext j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [stack, -Fin.natAdd_eq_addNat]
      map_smul' := by
        intro a U
        apply Prod.ext
        · funext i j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [stack, -Fin.natAdd_eq_addNat]
        · funext j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [stack, -Fin.natAdd_eq_addNat] }
  L.mkContinuous 1 fun v ↦ by rw [one_mul]; exact stack_norm v

theorem apply_stack (Z W : Pair H d n) (v : H) (i : Fin d) :
    applyPair (stack (Z,W)) v i = applyPair Z v i + applyPair W v i := by
  unfold applyPair
  rw [Fin.sum_univ_add]
  simp only [stack, Fin.append_left, Fin.append_right]

theorem apply_scaled (a : ℝ) (Z : Pair H d n) (v : H) (i : Fin d) :
    applyPair (a • Z) v i = a^2 * applyPair Z v i := by
  unfold applyPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change a * Z.1 i j * (a * Z.2 j v) = _
  ring

theorem represents_stack {X : Rows H d} {Z W : Pair H d n} (f : Represents X Z)
    (g : Represents X W) {a b : ℝ} (e : a^2 + b^2 = 1) :
    Represents X (stack (a • Z, b • W)) := by
  constructor
  · intro v i
    rw [apply_stack, apply_scaled, apply_scaled, ← f.product, ← g.product,
      ← add_mul, e, one_mul]
  · rw [Fin.forall_fin_add]
    simp only [stack, Fin.append_left, Fin.append_right, Prod.smul_fst, Pi.smul_apply]
    constructor
    · intro j
      obtain ⟨v, hv⟩ := f.image j
      exact ⟨a • v, fun i ↦ by rw [hv, map_smul]⟩
    · intro j
      obtain ⟨v, hv⟩ := g.image j
      exact ⟨b • v, fun i ↦ by rw [hv, map_smul]⟩

theorem represents_zero : Represents (0 : Rows H d) (0 : Pair H d n) :=
  ⟨by simp [applyPair], fun _ ↦ ⟨0, by simp⟩⟩

theorem represents_banks {X : Rows H d} {F : ℕ → ℝ → Pair H d n}
    (D : Gaps) (R : Radii) (x : ℝ) (rep : ∀ k, Represents X (F k x))
    (zero : x ∈ D.zeros → X = 0) :
    Represents X (stack (bank D R F 0 x, bank D R F 1 x)) := by
  by_cases hx : x ∈ D.zeros
  · have empty (p k) : piece D R F p k x = 0 := by
      have off : x ∉ tsupport ((D.shells R).cutoff k) := fun h ↦ D.outside R h hx
      unfold piece
      split
      · exact (term_zero off).eq_of_nhds
      · rfl
    have both (p) : bank D R F p x = 0 := by simp [bank, empty]
    rw [both, both, zero hx]
    exact (show stack ((0 : Pair H d n),0) = 0 from map_zero stackL).symm ▸ represents_zero
  obtain ⟨k, sum, off⟩ := (D.shells R).adjacent x (D.pos hx)
  have active (l) (hl : l = k ∨ l = k+1) :
      bank D R F (l%2) x = (D.shells R).cutoff l x • F l x := by
    unfold bank
    rw [tsum_eq_single l]
    · simp [piece, term]
    · intro j hj
      unfold piece
      split
      · next e =>
        unfold term
        rw [off j (by omega) (by omega), zero_smul]
      · rfl
  have a := active k (.inl rfl)
  have b := active (k+1) (.inr rfl)
  rcases show k%2 = 0 ∨ k%2 = 1 by omega with e | e
  · rw [e] at a
    rw [show (k+1)%2 = 1 by omega] at b
    rw [a, b]
    exact represents_stack (rep k) (rep (k+1)) sum
  · rw [e] at a
    rw [show (k+1)%2 = 0 by omega] at b
    rw [b, a]
    exact represents_stack (rep (k+1)) (rep k) ((add_comm _ _).trans sum)

end Submersion.Interval.Assembly
