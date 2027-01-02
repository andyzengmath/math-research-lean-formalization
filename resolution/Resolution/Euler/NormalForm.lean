module

public import Resolution.Analysis.Dilation
public import Resolution.Euler.BlockForm
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The coarse normal form of the Euler equation

Let `C(s, y)` be a smooth real square matrix near the point `(s₀, 0)`, and let `E` be the Euler
field in the normal variables `y`. Lemma 3.3 of the paper says that there is a smooth invertible
matrix `G` near this point with `E(G) + G C = M G`, where `M` is in normal form
(`exists_coarse_normal_form`): after a numbering of the indices

`M = diag(W + B₀(s) + N(s, y), C_bad(s, y))`,

where `W` is a diagonal matrix with integer entries, the labels; the matrix `B₀` is block diagonal
for the blocks given by equal labels, and all its eigenvalues have modulus less than `1 / 4`; the
entry `(i, j)` of `N` is zero or a homogeneous polynomial in `y` of degree `label i - label j > 0`;
and `C_bad(s, 0)` has no integer eigenvalue. In the code `E` is the space of the parameters.

The matrix `B = B₀ + N` satisfies the scaling law `B(s, t y) = t ^ W B(s, y) t ^ (-W)` for `t ≠ 0`
(`valueMatrix_smul_eq_conj`), because its entry `(i, j)` is homogeneous of degree
`label i - label j` (`homogeneous_C_add`). It has the same eigenvalues as `B₀`, because `N` is
strictly triangular for the order of the labels (`spectrum_add_of_blockTriangular`).

For the proof a matrix `P(s)` brings the residue `C(s, 0)` to block form (`exists_residue_blocks`).
Since `P` does not depend on `y`, a solution `G` for the coefficient matrix `P C P⁻¹` gives the
solution `G P` for `C` (`eulerDerivative_mul_parameter`). So the theorem follows from
`exists_normal_form_of_residue_blocks` and a numbering of the indices of the blocks.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-! ### The numbering of the blocks -/

/-- The indices of the blocks `some n` can be numbered by `Fin g` in the order of the integers `n`,
and the indices of the block `none` by `Fin b`. -/
private theorem exists_numbering {m : ℕ} (block : Fin m → Option ℤ) :
    ∃ (g b : ℕ) (e : Fin g ⊕ Fin b ≃ Fin m) (label : Fin g → ℤ), Monotone label ∧
      (∀ i, block (e (.inl i)) = some (label i)) ∧ ∀ j, block (e (.inr j)) = none := by
  let p (i : Fin m) : Prop := (block i).isSome = true
  let σ : Fin (Fintype.card {i // p i}) ≃ {i // p i} := (Fintype.equivFin _).symm
  let τ : Fin (Fintype.card {i // ¬p i}) ≃ {i // ¬p i} := (Fintype.equivFin _).symm
  let label i := (block (σ i).1).get (σ i).2
  refine ⟨_, _, (Equiv.sumCongr ((Tuple.sort label).trans σ) τ).trans (Equiv.sumCompl p),
    label ∘ Tuple.sort label, Tuple.monotone_sort label, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact (Option.some_get _).symm
  · exact Option.not_isSome_iff_eq_none.mp (τ j).2

/-! ### The eigenvalues of the blocks -/

section Spectrum

variable {ι ι' κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [DecidableEq κ] [DecidableEq κ']

/-- The eigenvalues of a block do not depend on the numbering of its indices. -/
private theorem spectrum_submatrix_eq_blockSpectrum (D : Matrix ι ι ℝ) {block : ι → κ} {k : κ}
    (f : ι' ≃ {i // block i = k}) :
    spectrum ℂ ((D.submatrix (fun i ↦ (f i : ι)) fun i ↦ (f i : ι)).map (algebraMap ℝ ℂ)) =
      blockSpectrum D block k := by
  rw [← AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ f)]
  refine congrArg (spectrum ℂ) (Matrix.ext fun i j ↦ ?_)
  simp [Matrix.toSquareBlock_def]

/-- If the block `k` of `D` is the sum of the number `a` and the block `l` of `B`, then `z + a` is
an eigenvalue of this block for every eigenvalue `z` of the block `l` of `B`. -/
private theorem add_mem_blockSpectrum {D : Matrix ι ι ℝ} {B : Matrix ι' ι' ℝ} {block : ι → κ}
    {label : ι' → κ'} {k : κ} {l : κ'} {a : ℝ} (f : {i // label i = l} ≃ {i // block i = k})
    (h : ∀ i j, D (f i) (f j) = (if i = j then a else 0) + B i j) {z : ℂ}
    (hz : z ∈ blockSpectrum B label l) : z + a ∈ blockSpectrum D block k := by
  have e : (D.submatrix (fun i ↦ (f i : ι)) fun i ↦ (f i : ι)).map (algebraMap ℝ ℂ) =
      algebraMap ℂ _ (a : ℂ) + (B.toSquareBlock label l).map (algebraMap ℝ ℂ) := by
    ext i j
    by_cases ij : i = j <;>
      simp [h, ij, Matrix.toSquareBlock_def, Matrix.algebraMap_matrix_apply]
  rw [← spectrum_submatrix_eq_blockSpectrum D f, e, spectrum.add_mem_add_iff]
  exact hz

/-- The eigenvalues of `B₀ + N` are those of `B₀` if `B₀` is block diagonal and `N` is strictly
triangular for the order of the labels of the blocks. -/
theorem spectrum_add_of_blockTriangular {label : ι → ℤ} {B₀ N : Matrix ι ι ℝ}
    (diag : ∀ i j, label i ≠ label j → B₀ i j = 0) (lower : ∀ i j, N i j ≠ 0 → label j < label i) :
    spectrum ℂ ((B₀ + N).map (algebraMap ℝ ℂ)) = spectrum ℂ (B₀.map (algebraMap ℝ ℂ)) := by
  have zero {i j : ι} (h : label i ≤ label j) : N i j = 0 := by
    by_contra ne
    exact (lower i j ne).not_ge h
  have triangular : (B₀ + N).BlockTriangular fun i ↦ -label i := fun i j h ↦ by
    have lt : label i < label j := neg_lt_neg_iff.mp h
    rw [Matrix.add_apply, diag i j lt.ne, zero lt.le, add_zero]
  ext z
  rw [mem_spectrum_iff_of_blockTriangular triangular,
    mem_spectrum_iff_of_blockDiagonal (block := fun i ↦ -label i)
      fun i j h ↦ diag i j fun h' ↦ h (congrArg Neg.neg h')]
  refine exists_congr fun k ↦ ?_
  have e : (B₀ + N).toSquareBlock (fun i ↦ -label i) k =
      B₀.toSquareBlock (fun i ↦ -label i) k := by
    ext i j
    have h : label i = label j := neg_injective (i.2.trans j.2.symm)
    simp [zero h.le]
  rw [blockSpectrum, blockSpectrum, e]

end Spectrum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c : ℕ}

/-! ### Homogeneous matrices -/

section Homogeneous

variable {g : ℕ} {label : Fin g → ℤ} {B₀ : Matrix (Fin g) (Fin g) (smoothOn V)}
  {N B : Matrix (Fin g) (Fin g) (Poly V c)}

/-- The values of the sum of a matrix of functions of the parameter and a polynomial matrix. -/
theorem valueMatrix_C_add (B₀ : Matrix (Fin g) (Fin g) (smoothOn V))
    (N : Matrix (Fin g) (Fin g) (Poly V c)) {x : E × Coord c} (h : x.1 ∈ V) :
    valueMatrix (B₀.map MvPolynomial.C + N) x =
      B₀.map (evalAt ⟨x.1, h⟩) + valueMatrix N x := by
  ext i j
  have sum : value (MvPolynomial.C (B₀ i j) + N i j) x =
      value (MvPolynomial.C (B₀ i j)) x + value (N i j) x := by
    simp only [value_of_mem _ h, map_add]
  exact sum.trans (congrArg (· + _) (value_C _ h))

/-- Let `B₀` be block diagonal, and let the entries `(i, j)` of `N` be homogeneous of degree
`label i - label j`. Then the entries of `B₀ + N` are homogeneous of these degrees. -/
theorem homogeneous_C_add (diag : ∀ i j, label i ≠ label j → B₀ i j = 0)
    (hN : Homogeneous (fun i ↦ -label i) (fun i ↦ -label i) N) :
    Homogeneous (fun i ↦ -label i) (fun i ↦ -label i) (B₀.map MvPolynomial.C + N) := by
  intro i j k h
  by_cases hk : (N i j).coeff k = 0
  · rw [Matrix.add_apply, Matrix.map_apply, AddMonoidAlgebra.coeff_add, _root_.add_apply, hk,
      add_zero, MvPolynomial.coeff_C] at h
    obtain ⟨rfl, ne⟩ := ite_ne_right_iff.mp h
    have e : label i = label j := by
      by_contra not
      exact ne (diag i j not)
    simp [e]
  · exact hN i j k hk

/-- The scaling law of the paper for a matrix `B` whose entries `(i, j)` are homogeneous polynomials
of degree `label i - label j`: for the diagonal matrix `W` with the entries `label i` and for
`t ≠ 0` it satisfies `B(s, t y) = t ^ W B(s, y) t ^ (-W)`. -/
theorem valueMatrix_smul_eq_conj (hB : Homogeneous (fun i ↦ -label i) (fun i ↦ -label i) B) {t : ℝ}
    (ht : t ≠ 0) (s : E) (y : Coord c) :
    valueMatrix B (s, t • y) = Matrix.diagonal (fun i ↦ t ^ label i) * valueMatrix B (s, y) *
      Matrix.diagonal fun i ↦ t ^ (-label i) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, valueMatrix_dilate hB,
    show -label j - -label i = label i + -label j by ring, zpow_add₀ ht]
  ring

end Homogeneous

/-! ### The normal form -/

/-- The eigenvalues of the good part. Let `D` be a matrix such that the eigenvalues of the block
`some n` have a distance less than `δ` from `n` for every `n`. Let the indices of these blocks be
numbered by `Fin g`, and let `diag(label) + B` be the part of `D` for these indices, where `B` is
block diagonal. Then the eigenvalues of `B` have modulus less than `δ`. -/
private theorem norm_lt_of_mem_spectrum {m g b : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    {block : Fin m → Option ℤ} {δ : ℝ} {e : Fin g ⊕ Fin b ≃ Fin m} {label : Fin g → ℤ}
    {B : Matrix (Fin g) (Fin g) ℝ}
    (near : ∀ n : ℤ, ∀ z ∈ blockSpectrum D block (some n), ‖z - n‖ < δ)
    (good : ∀ i, block (e (.inl i)) = some (label i)) (bad : ∀ j, block (e (.inr j)) = none)
    (diag : ∀ i j, label i ≠ label j → B i j = 0)
    (hB : ∀ i j, D (e (.inl i)) (e (.inl j)) = (if i = j then (label i : ℝ) else 0) + B i j)
    {z : ℂ} (hz : z ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ))) : ‖z‖ < δ := by
  obtain ⟨l, hl⟩ := (mem_spectrum_iff_of_blockDiagonal diag).mp hz
  let f (i : {i // label i = l}) : {i // block i = some l} :=
    ⟨e (.inl i.1), (good i.1).trans (congrArg some i.2)⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩
    · exact Subtype.ext (Sum.inl_injective (e.injective (congrArg Subtype.val h)))
    · obtain ⟨i, hi⟩ := i
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases k with k | k
      · exact ⟨⟨k, Option.some_injective _ ((good k).symm.trans hi)⟩, rfl⟩
      · exact (Option.some_ne_none l (hi.symm.trans (bad k))).elim
  have mem := add_mem_blockSpectrum (D := D) (a := l) (Equiv.ofBijective f bij) (fun i j ↦ by
    have h := hB i.1 j.1
    simp only [i.2, ← Subtype.ext_iff] at h
    exact h) hl
  simpa using near l _ mem

/-- The eigenvalues of the bad part. If the distance of the eigenvalues of the block `none` of `D`
from every integer is positive, then the part of `D` for the indices of this block has no integer
eigenvalue. -/
private theorem intCast_notMem_spectrum {m g b : ℕ} {D : Matrix (Fin m) (Fin m) ℝ}
    {block : Fin m → Option ℤ} {r : ℝ} (nonneg : 0 ≤ r) {e : Fin g ⊕ Fin b ≃ Fin m}
    {label : Fin g → ℤ} (far : ∀ n : ℤ, ∀ z ∈ blockSpectrum D block none, r < ‖z - n‖)
    (good : ∀ i, block (e (.inl i)) = some (label i)) (bad : ∀ j, block (e (.inr j)) = none)
    (n : ℤ) : (n : ℂ) ∉ spectrum ℂ
      ((D.submatrix (fun j ↦ e (.inr j)) fun j ↦ e (.inr j)).map (algebraMap ℝ ℂ)) := by
  let f (j : Fin b) : {i // block i = none} := ⟨e (.inr j), bad j⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩
    · exact Sum.inr_injective (e.injective (congrArg Subtype.val h))
    · obtain ⟨i, hi⟩ := i
      obtain ⟨k, rfl⟩ := e.surjective i
      rcases k with k | k
      · exact (Option.some_ne_none _ ((good k).symm.trans hi)).elim
      · exact ⟨k, rfl⟩
  intro h
  have mem : (n : ℂ) ∈ blockSpectrum D block none := by
    rw [← spectrum_submatrix_eq_blockSpectrum D (Equiv.ofBijective f bij)]
    exact h
  have lt := far n _ mem
  rw [sub_self, norm_zero] at lt
  exact lt.not_ge nonneg

/-- The Euler derivative of the product of a matrix `G` and a matrix `P` that depends only on the
parameter is the product of the Euler derivative of `G` and `P`. -/
theorem eulerDerivative_mul_parameter {k l n : ℕ} {G : E × Coord c → Matrix (Fin k) (Fin l) ℝ}
    {P : E → Matrix (Fin l) (Fin n) ℝ} {x : E × Coord c}
    (hG : ∀ i j, DifferentiableAt ℝ (fun z ↦ G z i j) x)
    (hP : ∀ i j, DifferentiableAt ℝ (fun s ↦ P s i j) x.1) :
    eulerDerivative (fun z ↦ G z * P z.1) x = eulerDerivative G x * P x.1 := by
  have zero : eulerDerivative (fun z : E × Coord c ↦ P z.1) x = 0 := by
    ext i j
    have h : HasFDerivAt (fun z : E × Coord c ↦ P z.1 i j)
        ((fderiv ℝ (fun s ↦ P s i j) x.1).comp (ContinuousLinearMap.fst ℝ E (Coord c))) x :=
      (hP i j).hasFDerivAt.comp x hasFDerivAt_fst
    exact (congrArg (fun L ↦ L (euler x)) h.fderiv).trans
      (map_zero (fderiv ℝ (fun s ↦ P s i j) x.1))
  rw [eulerDerivative_mul (H := fun z ↦ P z.1) hG fun i j ↦ (hP i j).comp x differentiableAt_fst,
    zero, Matrix.mul_zero, add_zero]

/-- The numbering of the indices for a coefficient matrix `M` in normal form. Let the residue
`M(s, 0)` be block diagonal as in `exists_residue_blocks`, and let the entries of `M` outside of the
block `(none, none)` be those of `M(s, 0) + N(s, y)` for a polynomial matrix `N` as in
`exists_normal_form_of_residue_blocks`. Then `M = diag(W + B₀ + N', C_bad)` after a numbering of the
indices, with the properties of the normal form. -/
private theorem exists_numbered_form {m : ℕ} {ε δ : ℝ} (pos : 0 < ε) (nonneg : 0 ≤ δ)
    {block : Fin m → Option ℤ} {N : Matrix (Fin m) (Fin m) (Poly V c)}
    {M : E × Coord c → Matrix (Fin m) (Fin m) ℝ}
    (smooth : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) ((V : Set E) ×ˢ Metric.ball 0 ε))
    (diag : ∀ s ∈ V, ∀ i j, block i ≠ block j → M (s, 0) i j = 0)
    (near : ∀ s ∈ V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (M (s, 0)) block (some n), ‖z - n‖ < δ)
    (far : ∀ s ∈ V, ∀ n : ℤ, ∀ z ∈ blockSpectrum (M (s, 0)) block none, 3 * δ < ‖z - n‖)
    (hN : ∀ i j k, (N i j).coeff k ≠ 0 →
      k ≠ 0 ∧ ∃ l n : ℤ, block i = some l ∧ block j = some n ∧ (k.degree : ℤ) = l - n)
    (form : ∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, ∀ i j, ¬(block i = none ∧ block j = none) →
      M x i j = M (x.1, 0) i j + value (N i j) x) :
    ∃ (g b : ℕ) (e : Fin g ⊕ Fin b ≃ Fin m) (label : Fin g → ℤ)
      (B₀ : Matrix (Fin g) (Fin g) (smoothOn V)) (N' : Matrix (Fin g) (Fin g) (Poly V c))
      (Cbad : E × Coord c → Matrix (Fin b) (Fin b) ℝ),
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ Cbad x i j) ((V : Set E) ×ˢ Metric.ball 0 ε)) ∧
      (∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, M x =
        (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (label i : ℝ)) +
          valueMatrix (B₀.map MvPolynomial.C + N') x) 0 0 (Cbad x)).submatrix e.symm e.symm) ∧
      Monotone label ∧ (∀ n : ℤ, n ∈ Set.range label ↔ ∃ i, block i = some n) ∧
      (∀ i j, label i ≠ label j → B₀ i j = 0) ∧
      (∀ s : V, ∀ z ∈ spectrum ℂ ((B₀.map (evalAt s)).map (algebraMap ℝ ℂ)), ‖z‖ < δ) ∧
      (∀ i j, N' i j ≠ 0 → label j < label i) ∧
      Homogeneous (fun i ↦ -label i) (fun i ↦ -label i) N' ∧
      ∀ s ∈ V, ∀ n : ℤ, (n : ℂ) ∉ spectrum ℂ ((Cbad (s, 0)).map (algebraMap ℝ ℂ)) := by
  obtain ⟨g, b, e, label, mono, good, bad⟩ := exists_numbering block
  have mem {s : E} (hs : s ∈ V) : (s, (0 : Coord c)) ∈ (V : Set E) ×ˢ Metric.ball 0 ε :=
    ⟨hs, Metric.mem_ball_self pos⟩
  let entry (i j : Fin g) (s : E) : ℝ :=
    M (s, 0) (e (.inl i)) (e (.inl j)) - if i = j then (label i : ℝ) else 0
  have smoothEntry (i j : Fin g) : ContDiffOn ℝ ∞ (entry i j) V :=
    ((smooth _ _).comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ mem hs).sub
      contDiffOn_const
  let B₀ : Matrix (Fin g) (Fin g) (smoothOn V) := Matrix.of fun i j ↦
    ⟨fun s ↦ entry i j s, entry i j, smoothEntry i j, fun _ ↦ rfl⟩
  have hB₀ (s : V) (i j : Fin g) : M ((s : E), 0) (e (.inl i)) (e (.inl j)) =
      (if i = j then (label i : ℝ) else 0) + B₀.map (evalAt s) i j :=
    (add_sub_cancel _ _).symm
  have diagB (i j : Fin g) (h : label i ≠ label j) : B₀ i j = 0 := by
    refine Subtype.ext (funext fun s ↦ ?_)
    have ne : i ≠ j := fun h' ↦ h (congrArg label h')
    have zero := diag s s.2 (e (.inl i)) (e (.inl j)) (by rwa [good, good, ne_eq, Option.some_inj])
    change entry i j s = 0
    simp [entry, zero, ne]
  have zero {i j : Fin m} (h : block i = none ∨ block j = none) : N i j = 0 := by
    by_contra ne
    obtain ⟨k, hk⟩ := MvPolynomial.ne_zero_iff.mp ne
    obtain ⟨_, l, n, hl, hn, _⟩ := hN i j k hk
    rcases h with h | h
    · exact Option.some_ne_none l (hl.symm.trans h)
    · exact Option.some_ne_none n (hn.symm.trans h)
  have degree {i j : Fin g} {k : Fin c →₀ ℕ} (h : (N (e (.inl i)) (e (.inl j))).coeff k ≠ 0) :
      k ≠ 0 ∧ (k.degree : ℤ) = label i - label j := by
    obtain ⟨ne, l, n, hl, hn, deg⟩ := hN _ _ k h
    obtain rfl := Option.some_injective _ ((good i).symm.trans hl)
    obtain rfl := Option.some_injective _ ((good j).symm.trans hn)
    exact ⟨ne, deg⟩
  refine ⟨g, b, e, label, B₀, Matrix.of fun i j ↦ N (e (.inl i)) (e (.inl j)),
    fun x ↦ (M x).submatrix (fun j ↦ e (.inr j)) fun j ↦ e (.inr j), fun i j ↦ smooth _ _,
    fun x hx ↦ ?_, mono, fun n ↦ ⟨?_, ?_⟩, diagB, fun s z hz ↦ ?_, fun i j h ↦ ?_,
    fun i j k h ↦ ?_, fun s hs n ↦ ?_⟩
  · have blocks : (M x).submatrix e e =
        Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (label i : ℝ)) + valueMatrix
          (B₀.map MvPolynomial.C + Matrix.of fun i j ↦ N (e (.inl i)) (e (.inl j))) x) 0 0
          ((M x).submatrix (fun j ↦ e (.inr j)) fun j ↦ e (.inr j)) := by
      have value_zero : value (0 : Poly V c) x = 0 := by simp [value]
      ext (i | i) (j | j)
      · rw [valueMatrix_C_add _ _ hx.1, Matrix.fromBlocks_apply₁₁, Matrix.add_apply,
          Matrix.add_apply, Matrix.diagonal_apply, ← add_assoc, ← hB₀ ⟨x.1, hx.1⟩]
        exact form x hx _ _ fun h ↦ Option.some_ne_none _ ((good i).symm.trans h.1)
      · refine (form x hx _ _ fun h ↦ Option.some_ne_none _ ((good i).symm.trans h.1)).trans ?_
        rw [diag x.1 hx.1 _ _ (by rw [good, bad]; exact Option.some_ne_none _),
          zero (.inr (bad j)), value_zero, add_zero]
        rfl
      · refine (form x hx _ _ fun h ↦ Option.some_ne_none _ ((good j).symm.trans h.2)).trans ?_
        rw [diag x.1 hx.1 _ _ (by rw [good, bad]; exact (Option.some_ne_none _).symm),
          zero (.inl (bad i)), value_zero, add_zero]
        rfl
      · rfl
    rw [← blocks, Matrix.submatrix_submatrix, e.self_comp_symm, Matrix.submatrix_id_id]
  · rintro ⟨i, rfl⟩
    exact ⟨_, good i⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k | k, rfl⟩ := e.surjective i
    · exact ⟨k, Option.some_injective _ ((good k).symm.trans hi)⟩
    · exact (Option.some_ne_none n (hi.symm.trans (bad k))).elim
  · refine norm_lt_of_mem_spectrum (near s s.2) good bad (fun i j h ↦ ?_) (hB₀ s) hz
    rw [Matrix.map_apply, diagB i j h, map_zero]
  · obtain ⟨k, hk⟩ := MvPolynomial.ne_zero_iff.mp h
    obtain ⟨ne, deg⟩ := degree hk
    have ne' : k.degree ≠ 0 := fun h' ↦ ne ((Finsupp.degree_eq_zero_iff k).mp h')
    omega
  · have deg := (degree h).2
    change (k.degree : ℤ) = -label j - -label i
    omega
  · exact intCast_notMem_spectrum (mul_nonneg (by norm_num) nonneg) (far s hs) good bad n

/-- **Lemma 3.3 of the paper**, the coarse normal form of the Euler equation. Let `C(s, y)` be a
real square matrix that is smooth near the point `(s₀, 0)`, and write `E(G)` for the derivative of a
matrix `G` along the Euler field in the variables `y` (`eulerDerivative`). Then there are a tube
`V × B_ε` around this point, where `B_ε` is a ball for the maximum norm, and a matrix `G` of smooth
functions on the tube that is invertible at every point of it and satisfies `E(G) + G C = M G` with

`M = diag(W + B₀(s) + N(s, y), C_bad(s, y))`

for a numbering `e` of the indices by `Fin g ⊕ Fin b`. Each of the two diagonal blocks can be empty.

* `W` is the diagonal matrix with the integer entries `label i`. The labels are in increasing order,
  so the indices with equal labels form blocks of consecutive indices. The labels that occur are the
  integer eigenvalues of `C(s₀, 0)`.
* `B₀` is a matrix of smooth functions on `V` that is block diagonal and commutes with `W`: its
  entry `(i, j)` vanishes if `label i ≠ label j`. All complex eigenvalues of `B₀(s)` have modulus
  less than `1 / 4`.
* `N` is a matrix of polynomials in `y` whose coefficients are smooth functions on `V`. Its entry
  `(i, j)` vanishes unless `label j < label i`, and it is homogeneous of degree `label i - label j`.
* `C_bad` is smooth on the tube, and `C_bad(s, 0)` has no integer eigenvalue for `s` in `V`.

The last two conclusions are those of the lemma for the matrix `B = B₀ + N`. In the code this is the
polynomial matrix `B₀.map MvPolynomial.C + N`, and `valueMatrix` gives its values. Both conclusions
hold for all `s` in `V` and all `y`, not only for `y` in the ball: for `t ≠ 0` the matrix `B`
satisfies `B(s, t y) = t ^ W B(s, y) t ^ (-W)`, and all complex eigenvalues of `B(s, y)` have
modulus less than `1 / 4`. -/
theorem exists_coarse_normal_form [FiniteDimensional ℝ E] {m : ℕ} {s₀ : E}
    {C : E × Coord c → Matrix (Fin m) (Fin m) ℝ} (hC : SmoothMatrix C (s₀, (0 : Coord c))) :
    ∃ (V : Opens E) (ε : ℝ) (g b : ℕ) (e : Fin g ⊕ Fin b ≃ Fin m) (label : Fin g → ℤ)
      (B₀ : Matrix (Fin g) (Fin g) (smoothOn V)) (N : Matrix (Fin g) (Fin g) (Poly V c))
      (Cbad : E × Coord c → Matrix (Fin b) (Fin b) ℝ)
      (G : E × Coord c → Matrix (Fin m) (Fin m) ℝ),
      s₀ ∈ V ∧ 0 < ε ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ G x i j) ((V : Set E) ×ˢ Metric.ball 0 ε)) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun x ↦ Cbad x i j) ((V : Set E) ×ˢ Metric.ball 0 ε)) ∧
      (∀ x ∈ (V : Set E) ×ˢ Metric.ball 0 ε, IsUnit (G x) ∧
        eulerDerivative G x + G x * C x =
          (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (label i : ℝ)) +
            valueMatrix (B₀.map MvPolynomial.C + N) x) 0 0 (Cbad x)).submatrix e.symm e.symm *
            G x) ∧
      Monotone label ∧
      (∀ n : ℤ, n ∈ Set.range label ↔
        (n : ℂ) ∈ spectrum ℂ ((C (s₀, 0)).map (algebraMap ℝ ℂ))) ∧
      (∀ i j, label i ≠ label j → B₀ i j = 0) ∧
      (∀ s : V, ∀ z ∈ spectrum ℂ ((B₀.map (evalAt s)).map (algebraMap ℝ ℂ)), ‖z‖ < 1 / 4) ∧
      (∀ i j, N i j ≠ 0 → label j < label i) ∧
      Homogeneous (fun i ↦ -label i) (fun i ↦ -label i) N ∧
      (∀ s ∈ V, ∀ n : ℤ, (n : ℂ) ∉ spectrum ℂ ((Cbad (s, 0)).map (algebraMap ℝ ℂ))) ∧
      (∀ (s : E) (y : Coord c) (t : ℝ), t ≠ 0 →
        valueMatrix (B₀.map MvPolynomial.C + N) (s, t • y) =
          Matrix.diagonal (fun i ↦ t ^ label i) * valueMatrix (B₀.map MvPolynomial.C + N) (s, y) *
            Matrix.diagonal fun i ↦ t ^ (-label i)) ∧
      ∀ s ∈ V, ∀ y : Coord c, ∀ z ∈ spectrum ℂ
        ((valueMatrix (B₀.map MvPolynomial.C + N) (s, y)).map (algebraMap ℝ ℂ)), ‖z‖ < 1 / 4 := by
  have residue : SmoothMatrix (fun s ↦ C (s, 0)) s₀ := fun i j ↦
    SmoothNear.comp (f := fun x ↦ C x i j) (q := fun s ↦ (s, (0 : Coord c))) (hC i j)
      (.of_contDiff (contDiff_id.prodMk contDiff_const))
  obtain ⟨block, P, D, δ, posδ, ltδ, labels, sP, _, near⟩ := exists_residue_blocks residue
  have sP' : SmoothMatrix (fun x : E × Coord c ↦ P x.1) (s₀, 0) := fun i j ↦
    SmoothNear.comp (f := fun s ↦ P s i j) (q := Prod.fst) (sP i j) (.of_contDiff contDiff_fst)
  let C' : E × Coord c → Matrix (Fin m) (Fin m) ℝ := fun x ↦ P x.1 * C x * (P x.1)⁻¹
  have sC' : SmoothMatrix C' (s₀, 0) := (sP'.mul hC).mul (sP'.inv
    ((Matrix.isUnit_iff_isUnit_det _).mp near.self_of_nhds.1).ne_zero)
  obtain ⟨V, ε, hs, pos, tube⟩ := exists_tube_of_eventually (sC'.eventually.and
    ((continuous_fst.tendsto (s₀, (0 : Coord c))).eventually (sP.eventually.and near)))
  have smooth (i j : Fin m) :
      ContDiffOn ℝ ∞ (fun x ↦ C' x i j) ((V : Set E) ×ˢ Metric.ball 0 ε) :=
    fun x hx ↦ ((tube x hx).1 i j).contDiffAt.contDiffWithinAt
  have unit {x : E × Coord c} (hx : x ∈ (V : Set E) ×ˢ Metric.ball 0 ε) : IsUnit (P x.1) :=
    (tube x hx).2.2.1
  have zero {s : E} (hs : s ∈ V) : (s, (0 : Coord c)) ∈ (V : Set E) ×ˢ Metric.ball 0 ε :=
    ⟨hs, Metric.mem_ball_self pos⟩
  have conj (s : E) (hs : s ∈ V) : C' (s, 0) = D s := by
    have h : P s * C (s, 0) = D s * P s := (tube _ (zero hs)).2.2.2.1
    change P s * C (s, 0) * (P s)⁻¹ = D s
    rw [h, Matrix.mul_nonsing_inv_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp (unit (zero hs)))]
  have diag (s : E) (hs : s ∈ V) : ∀ i j, block i ≠ block j → C' (s, 0) i j = 0 :=
    conj s hs ▸ (tube _ (zero hs)).2.2.2.2.1
  have good (s : E) (hs : s ∈ V) : ∀ n : ℤ, ∀ z ∈ blockSpectrum (C' (s, 0)) block (some n),
      ‖z - n‖ < δ := conj s hs ▸ (tube _ (zero hs)).2.2.2.2.2.1
  have bad (s : E) (hs : s ∈ V) : ∀ n : ℤ, ∀ z ∈ blockSpectrum (C' (s, 0)) block none,
      3 * δ < ‖z - n‖ := conj s hs ▸ (tube _ (zero hs)).2.2.2.2.2.2
  obtain ⟨V', ε', N, M, G, hs', leV, pos', leε, hN, sM, residueM, form, sG, _, eq⟩ :=
    exists_normal_form_of_residue_blocks pos smooth ltδ diag good bad hs
  have sub {x : E × Coord c} (hx : x ∈ (V' : Set E) ×ˢ Metric.ball 0 ε') :
      x ∈ (V : Set E) ×ˢ Metric.ball 0 ε := ⟨leV hx.1, Metric.ball_subset_ball leε hx.2⟩
  obtain ⟨g, b, e, label, B₀, N', Cbad, sCbad, block_eq, mono, range, diagB, small, lower, homog,
      nonint⟩ := exists_numbered_form pos' posδ.le sM
    (fun s hs ↦ residueM s hs ▸ diag s (leV hs)) (fun s hs ↦ residueM s hs ▸ good s (leV hs))
    (fun s hs ↦ residueM s hs ▸ bad s (leV hs)) hN
    (fun x hx i j h ↦ residueM x.1 hx.1 ▸ form x hx i j h)
  refine ⟨V', ε', g, b, e, label, B₀, N', Cbad, fun x ↦ G x * P x.1, hs', pos', fun i j ↦ ?_,
    sCbad, fun x hx ↦ ⟨(eq x hx).1.mul (unit (sub hx)), ?_⟩, mono,
    fun n ↦ (range n).trans (labels n), diagB, fun s z hz ↦ (small s z hz).trans ltδ, lower, homog,
    nonint, fun s y t ht ↦ valueMatrix_smul_eq_conj (homogeneous_C_add diagB homog) ht s y,
    fun s hs y z hz ↦ ?_⟩
  · have smoothP (a : Fin m) :
        ContDiffOn ℝ ∞ (fun x ↦ P x.1 a j) ((V' : Set E) ×ˢ Metric.ball (0 : Coord c) ε') :=
      fun x hx ↦ (((tube x (sub hx)).2.1 a j).contDiffAt.comp x contDiffAt_fst).contDiffWithinAt
    exact ContDiffOn.sum (s := Finset.univ) fun a _ ↦ (sG i a).mul (smoothP a)
  · have op : IsOpen ((V' : Set E) ×ˢ Metric.ball (0 : Coord c) ε') :=
      V'.isOpen.prod Metric.isOpen_ball
    have comm : P x.1 * C x = C' x * P x.1 :=
      (Matrix.nonsing_inv_mul_cancel_right _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp (unit (sub hx)))).symm
    rw [eulerDerivative_mul_parameter
        (fun i j ↦ ((sG i j).contDiffAt (op.mem_nhds hx)).differentiableAt (by simp))
        (fun i j ↦ ((tube x (sub hx)).2.1 i j).differentiableAt),
      Matrix.mul_assoc, comm, ← Matrix.mul_assoc, ← Matrix.add_mul, (eq x hx).2, Matrix.mul_assoc,
      block_eq x hx]
  · rw [valueMatrix_C_add _ _ hs, spectrum_add_of_blockTriangular (label := label)] at hz
    · exact (small ⟨s, hs⟩ z hz).trans ltδ
    · intro i j h
      rw [Matrix.map_apply, diagB i j h, map_zero]
    · refine fun i j h ↦ lower i j fun h' ↦ h ?_
      change value (N' i j) (s, y) = 0
      simp [h', value]

end Resolution
