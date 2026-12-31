module

public import GlobalResolutions.BarMatrixCoeffBlock
public import GlobalResolutions.FrameExtension

@[expose] public section

/-!
# Embedding rectangular matrices in a common frame

Each embedding selects coordinate vectors. Padding a matrix with zeros
outside its selected rows and columns respects composition, even when
the intermediate summand is empty.
-/

open scoped Matrix Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.ProjectiveFrame

variable {n a b c : Type*} [DecidableEq n]

/-- Column i is the coordinate vector at e i. -/
def inclusion (e : a ↪ n) : Matrix n a ℝ :=
  Matrix.of fun r i => if r = e i then 1 else 0

theorem transpose_inclusion_mul [Fintype n] [DecidableEq a] (e : a ↪ n) :
    (inclusion e)ᵀ * inclusion e = 1 := by
  ext i j
  simp [inclusion, Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]

variable [Fintype a]

theorem inclusion_mulVec (e : a ↪ n) (v : a → ℝ) (i : a) :
    (inclusion e).mulVec v (e i) = v i := by
  classical
  simp [inclusion, Matrix.mulVec, dotProduct, ite_mul]

variable [Fintype b]

/-- Use e for the target coordinates and f for the source coordinates. -/
def pad (e : a ↪ n) (f : b ↪ n) (M : Matrix a b ℝ) : Matrix n n ℝ :=
  inclusion e * M * (inclusion f)ᵀ

theorem pad_apply (e : a ↪ n) (f : b ↪ n) (M : Matrix a b ℝ) (i : a) (l : b) :
    pad e f M (e i) (f l) = M i l := by
  classical
  simp [pad, Matrix.mul_apply, inclusion, ite_mul, mul_ite]

theorem pad_support (e : a ↪ n) (f : b ↪ n) (M : Matrix a b ℝ) {r s : n}
    (h : pad e f M r s ≠ 0) : ∃ i l, r = e i ∧ s = f l ∧ M i l ≠ 0 := by
  rw [pad, Matrix.mul_apply] at h
  obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hm := left_ne_zero_of_mul hl
  rw [Matrix.mul_apply] at hm
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  refine ⟨i, l, ?_, ?_, right_ne_zero_of_mul hi⟩
  · by_contra hr
    simp [inclusion, hr] at hi
  · by_contra hs
    simp [inclusion, hs] at hl

/-- The padded identity is the projector onto exactly the labeled summand. -/
theorem pad_one [DecidableEq a] {l : ℕ} (e : a ↪ n) (obj : n → Fin (l + 1)) (j : Fin (l + 1))
    (he : ∀ r, obj r = j ↔ r ∈ Set.range e) :
    pad e e 1 = projector obj j := by
  rw [pad, Matrix.mul_one]
  ext r s
  by_cases hr : obj r = j
  · obtain ⟨i, rfl⟩ := (he r).mp hr
    simp only [Matrix.mul_apply, inclusion, Matrix.of_apply, Matrix.transpose_apply,
      e.apply_eq_iff_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
    simp [projector, Matrix.diagonal_apply, hr, eq_comm]
  · have hn (i : a) : r ≠ e i := fun h => hr ((he r).mpr ⟨i, h.symm⟩)
    simp [Matrix.mul_apply, inclusion, hn, projector, Matrix.diagonal_apply, hr]

variable [Fintype n]

theorem pad_mul [Fintype c] (e : a ↪ n) (f : b ↪ n) (g : c ↪ n)
    (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    pad e f M * pad f g N = pad e g (M * N) := by
  classical
  rw [pad, pad, pad, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (inclusion f)ᵀ,
    transpose_inclusion_mul, Matrix.mul_one, Matrix.mul_assoc (inclusion e)]

theorem extends_pad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (e : a ↪ n) (f : b ↪ n) {u : E → Matrix a b ℝ} (hu : Extends S u) :
    Extends S (fun z => pad e f (u z)) :=
  ((extends_const (inclusion e)).matrix_mul hu).matrix_mul (extends_const (inclusion f)ᵀ)

end GlobalResolutions.Kernel.Bar.ProjectiveFrame
