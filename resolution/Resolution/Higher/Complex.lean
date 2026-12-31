module

public import Resolution.Algebra.Splice
public import Resolution.Higher.Derivations
public import Resolution.Higher.Weights
public import HolFol.Resolutions

/-!
# Structures of `L∞`-algebroids on finite complexes of free modules

A finite complex `F₀ ← F₁ ← F₂ ← ⋯` of free modules over a commutative algebra `R` and a family of
derivations of `R`, indexed by the frame of `F₀`, define an anchor from `F₁` to the derivations. The
term `Fᵢ₊₁` has the cohomological degree `-(i + 1)`. The file defines the structures of
`L∞`-algebroids on the sum of the terms after `F₀` that have the given differential and the given
anchor. They have no higher anchors, because all degrees are negative. They are the structures for
which the anchor is a strict morphism to the Lie–Rinehart algebra of a closed module of derivations.
The brackets with more than `F.length + 1` inputs vanish. If the complex is exact and the
derivations are independent, then the kernel of the anchor is acyclic, as the transfer theorem
requires.
-/

@[expose] public section

noncomputable section

open DirectSum HolFol HolFol.GSym
open scoped Matrix

namespace Resolution

/-- The data of a finite complex of finite free modules, indexed from its target
`F₀ ← F₁ ← F₂ ← ⋯`. It is not required that the products of consecutive matrices vanish; this
follows if the complex is exact (`FreeComplex.Exact.d_mul_d`). -/
structure FreeComplex (R : Type*) [CommRing R] where
  /-- The rank of `Fᵢ`. -/
  rank : ℕ → ℕ
  /-- The matrix of `Fᵢ₊₁ → Fᵢ`. -/
  d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) R
  /-- The number of terms after `F₀`. -/
  length : ℕ
  rank_eq_zero : ∀ i, length < i → rank i = 0

namespace FreeComplex

variable {R : Type*} [CommRing R] (F : FreeComplex R)

/-- The sum of the terms after `F₀`. The component `x i` lies in `Fᵢ₊₁`; it is zero for
`i ≥ F.length`. -/
abbrev Total : Type _ := ∀ i : ℕ, Fin (F.rank (i + 1)) → R

/-- The complex is exact at every term after `F₀`. -/
def Exact : Prop := ∀ i, Function.Exact (F.d (i + 1)).mulVec (F.d i).mulVec

variable {F} in
theorem Exact.d_mul_d (ex : F.Exact) (i : ℕ) : F.d i * F.d (i + 1) = 0 :=
  mul_eq_zero_of_exact_mulVec (ex i)

/-- The terms `Fᵢ₊₁` with `F.length ≤ i` are zero. -/
theorem eq_zero_of_length_le {i : ℕ} (hi : F.length ≤ i) (x : Fin (F.rank (i + 1)) → R) : x = 0 :=
  funext fun b ↦ (Fin.cast (F.rank_eq_zero (i + 1) (by omega)) b).elim0

/-- The element `x.2` of the frame of `Fᵢ₊₁`, where `i = x.1`, as an element of the total module. -/
def frameElement (x : Σ i, Fin (F.rank (i + 1))) : F.Total := Pi.single x.1 (Pi.single x.2 1)

/-- Every element of the total module is the combination of the frame elements whose coefficients
are its entries. -/
theorem sum_smul_frameElement (x : F.Total) :
    ∑ i ∈ Finset.range F.length, ∑ b, x i b • F.frameElement ⟨i, b⟩ = x := by
  funext i b
  have hi : i < F.length := by
    by_contra h
    exact (Fin.cast (F.rank_eq_zero (i + 1) (by omega)) b).elim0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hi) fun i' _ h ↦
    Finset.sum_eq_zero fun b' _ ↦ by simp [frameElement, Pi.single_eq_of_ne h.symm]]
  simp [frameElement, Pi.single_apply]

/-- The differential of the total module. -/
def differential : F.Total →ₗ[R] F.Total :=
  LinearMap.pi fun i ↦ (F.d (i + 1)).mulVecLin ∘ₗ
    LinearMap.proj (φ := fun i ↦ Fin (F.rank (i + 1)) → R) (i + 1)

variable (k : Type*) [CommRing k] [Algebra k R]

/-! ### The cohomological degree -/

/-- The elements of cohomological degree `n`: the term `Fᵢ₊₁` has degree `-(i + 1)`. -/
def degreePart (n : ℤ) : Submodule k F.Total where
  carrier := {x | ∀ i : ℕ, n ≠ -(i + 1) → x i = 0}
  add_mem' hx hy i h := by rw [Pi.add_apply, hx i h, hy i h, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' r x hx i h := by rw [Pi.smul_apply, hx i h, smul_zero]

theorem isInternal_degreePart : IsInternal (F.degreePart k) := by
  have eq : F.degreePart k = fun n ↦ Submodule.pi Set.univ fun i : ℕ ↦
      concGr k (Fin (F.rank (i + 1)) → R) (-(i + 1)) n := by
    ext n x
    simp [degreePart, mem_concGr, or_iff_not_imp_left]
  rw [eq]
  exact isInternal_pi (fun _ ↦ Decomposition.isInternal _) (Finset.range F.length)
    fun _ hi ↦ F.eq_zero_of_length_le (by simpa using hi)

/-- The total module as a graded module over the ring in degree zero. -/
def gradedModule : GrModule (Cdga.ofComm k R) F.Total where
  gr := F.degreePart k
  decomposition := (F.isInternal_degreePart k).chooseDecomposition
  smul_mem {i j a x} ha hx := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · intro l h
      rw [zero_add] at h
      rw [Pi.smul_apply, hx l h, smul_zero]
    · rw [zero_smul]; exact zero_mem _

theorem degreePart_eq_bot_of_nonneg {n : ℤ} (hn : 0 ≤ n) : F.degreePart k n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx ↦ funext fun i ↦ hx i (by omega)

theorem degreePart_eq_bot_of_lt {n : ℤ} (hn : n < -(F.length : ℤ)) : F.degreePart k n = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun x hx ↦ funext fun i ↦ by
    rcases lt_or_ge i F.length with h | h
    · exact hx i (by omega)
    · exact F.eq_zero_of_length_le h (x i)

variable {F} in
/-- The total module as a dg module over the ring in degree zero. -/
def dgModule (h : ∀ i, F.d i * F.d (i + 1) = 0) : DGModule (Cdga.ofComm k R) F.Total where
  toGrModule := F.gradedModule k
  d := F.differential.restrictScalars k
  d_mem {n x} hx i hi := by
    change F.d (i + 1) *ᵥ x (i + 1) = 0
    rw [hx (i + 1) (by push_cast; omega), Matrix.mulVec_zero]
  d_smul {i a} ha x := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · simp [Cdga.ofComm]
    · simp
  d_d x := by
    funext i
    change F.d (i + 1) *ᵥ (F.d (i + 1 + 1) *ᵥ x (i + 1 + 1)) = 0
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]

omit [Algebra k R] [CommRing k] in
/-- The total module is free, because only finitely many terms of the complex are not zero. -/
instance : Module.Free R F.Total :=
  let e : F.Total ≃ₗ[R] ∀ i : Fin F.length, Fin (F.rank (i + 1)) → R :=
    { toFun := fun x i ↦ x i
      invFun := fun x i ↦ if h : i < F.length then x ⟨i, h⟩ else 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ funext fun i ↦ by
        by_cases h : i < F.length
        · simp [h]
        · exact (F.eq_zero_of_length_le (not_lt.1 h) _).trans
            (F.eq_zero_of_length_le (not_lt.1 h) _).symm
      right_inv := fun x ↦ funext fun i ↦ by simp }
  .of_equiv e.symm

/-! ### The kernel of the augmentation -/

variable {F}

/-- In an exact complex, a cycle that the first matrix annihilates is a boundary. -/
theorem Exact.exists_differential_eq (ex : F.Exact) {x : F.Total} (hx : F.d 0 *ᵥ x 0 = 0)
    (dx : F.differential x = 0) : ∃ y, F.differential y = x := by
  have h (i : ℕ) : ∃ z, F.d (i + 1) *ᵥ z = x i := (ex i _).1 <| by
    cases i with
    | zero => exact hx
    | succ i => exact congrFun dx i
  choose z hz using h
  exact ⟨fun | 0 => 0 | i + 1 => z i, funext hz⟩

/-- Let the complex be exact, and let `p` be a linear map that vanishes exactly on the elements that
the first matrix annihilates. Then the kernel of `p` is an acyclic complex. -/
theorem Exact.exists_isAcyclicKernel (ex : F.Exact) {M : Type*} [AddCommGroup M] [Module R M]
    [Module k M] [IsScalarTower k R M] (p : F.Total →ₗ[R] M)
    (ker : ∀ x, p x = 0 ↔ F.d 0 *ᵥ x 0 = 0) :
    ∃ 𝓝 : FilModule (Cdga.ofComm k R) F.Total, IsAcyclicKernel (F.dgModule k ex.d_mul_d) p 𝓝 := by
  refine HolFol.exists_isAcyclicKernel _ (fun x ↦ (ker _).2 ?_)
    ((F.dgModule k ex.d_mul_d).exists_homogeneous_primitive (ρ := p)
      (fun _ ↦ F.degreePart_eq_bot_of_nonneg k) (fun i hi x hx ↦ (ker x).2 ?_)
      fun x dx px ↦ ex.exists_differential_eq ((ker x).1 px) dx)
  · change F.d 0 *ᵥ (F.d (0 + 1) *ᵥ x (0 + 1)) = 0
    rw [Matrix.mulVec_mulVec, ex.d_mul_d, Matrix.zero_mulVec]
  · rw [hx 0 (by simpa using hi), Matrix.mulVec_zero]

/-! ### The anchor and the structures on the complex -/

variable {k}

/-- The anchor for a family `D` of derivations: the matrix `F.d 0` gives the coefficients of the
image as a combination of the `D a`. -/
def anchor (F : FreeComplex R) (D : Fin (F.rank 0) → Derivation k R R) :
    F.Total →ₗ[R] Derivation k R R :=
  Fintype.linearCombination R D ∘ₗ (F.d 0).mulVecLin ∘ₗ
    LinearMap.proj (φ := fun i ↦ Fin (F.rank (i + 1)) → R) 0

theorem anchor_apply (D : Fin (F.rank 0) → Derivation k R R) (x : F.Total) :
    F.anchor D x = ∑ a, (F.d 0 *ᵥ x 0) a • D a := rfl

/-- If the derivations `D a` are independent, then the anchor vanishes exactly on the elements that
the first matrix annihilates. -/
theorem rangeRestrict_anchor_eq_zero_iff {D : Fin (F.rank 0) → Derivation k R R}
    (indep : LinearIndependent R D) (x : F.Total) :
    (F.anchor D).rangeRestrict x = 0 ↔ F.d 0 *ᵥ x 0 = 0 := by
  rw [← Submodule.coe_eq_zero]
  exact map_eq_zero_iff _ (linearIndependent_iff_injective_fintypeLinearCombination.1 indep)

/-- The `L∞`-algebroid `s` on the total module is a structure on the complex `F` with the anchor for
`D`: its unary bracket is the differential, and its anchor is the given anchor on `F₁` and vanishes
on the other terms. There are no higher anchors, because all degrees of the total module are
negative (`FreeComplex.strictAnchor`). -/
structure IsAlgebroid (F : FreeComplex R) (D : Fin (F.rank 0) → Derivation k R R)
    (s : LInfAlgebroid (F.gradedModule k)) : Prop where
  differential : ∀ x, s.q (ι _ x) = F.differential x
  anchor : s.anchor = F.anchor D

/-- The `L∞`-algebroids on the total module have no higher anchors. -/
theorem strictAnchor (s : PreLInfAlgebroid (F.gradedModule k)) : s.StrictAnchor :=
  s.strictAnchor_of_neg fun _ ↦ F.degreePart_eq_bot_of_nonneg k

variable {D : Fin (F.rank 0) → Derivation k R R} {s : LInfAlgebroid (F.gradedModule k)}

theorem IsAlgebroid.Q_ι (hs : F.IsAlgebroid D s) (f : R) (x : F.Total) :
    s.Q f (ι _ x) = F.anchor D x f := by
  rw [← hs.anchor, s.anchor_apply]

theorem anchor_mem_ofDerivations {L : Submodule R (Derivation k R R)}
    (hL : ∀ x, F.anchor D x ∈ L) (i : ℤ) (x : F.Total) (hx : x ∈ (F.gradedModule k).gr i) :
    ((F.anchor D).codRestrict L hL).restrictScalars k x ∈ (DGModule.ofDerivations L).gr i := by
  refine DGModule.mem_ofDerivations_gr.2 ?_
  by_cases h : i = -1
  · exact .inl h
  · refine .inr (Subtype.ext ?_)
    have : x 0 = 0 := hx 0 (by simpa using h)
    change F.anchor D x = 0
    simp [anchor_apply, this]

/-- The anchor is a strict morphism to the Lie–Rinehart algebra of every closed module of
derivations that contains its image. -/
theorem IsAlgebroid.isStrictHom (hs : F.IsAlgebroid D s) (L : Submodule R (Derivation k R R))
    (hL : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L) (hD : ∀ x, F.anchor D x ∈ L) :
    IsStrictHom s.toPreLInfAlgebroid (LInfAlgebroid.ofDerivations L hL).toPreLInfAlgebroid
      ((F.anchor D).codRestrict L hD) := by
  have h := (F.strictAnchor s.toPreLInfAlgebroid).isStrictHom_anchor hL (hs.anchor ▸ hD)
  simpa only [hs.anchor] using h

/-- Let `L` be a closed module of derivations that contains the image of the anchor. If the unary
bracket of `s` is the differential and the anchor is a strict morphism from `s` to the Lie–Rinehart
algebra `L`, then `s` is a structure on the complex. -/
theorem IsAlgebroid.of_isStrictHom (hs : ∀ x, s.q (ι _ x) = F.differential x)
    {L : Submodule R (Derivation k R R)} (hL : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L)
    (hD : ∀ x, F.anchor D x ∈ L) (hsp : IsStrictHom s.toPreLInfAlgebroid
      (LInfAlgebroid.ofDerivations L hL).toPreLInfAlgebroid ((F.anchor D).codRestrict L hD)) :
    F.IsAlgebroid D s := by
  refine ⟨hs, LinearMap.ext fun x ↦ Derivation.ext fun f ↦ ?_⟩
  rw [s.anchor_apply, hsp.map_Q, GSym.map_ι, LInfAlgebroid.ofDerivations_Q_ι]
  rfl

/-- The anchor of a bracket with the first input `x` is the commutator of the anchor of `x` and the
anchor of `letter _ c`, the part of the remaining word `c` that has one letter. In particular it
vanishes if the number of inputs is not two. -/
theorem IsAlgebroid.anchor_q (hs : F.IsAlgebroid D s) (x : F.Total)
    (c : GSym (F.gradedModule k).gr) :
    F.anchor D (s.q (ι _ x * c)) = ⁅F.anchor D x, F.anchor D (letter _ c)⁆ := by
  rw [← hs.anchor, (F.strictAnchor s.toPreLInfAlgebroid).anchor_q]

/-- The anchor of a binary bracket is the commutator of the anchors. -/
theorem IsAlgebroid.anchor_bracket (hs : F.IsAlgebroid D s) (x y : F.Total) :
    F.anchor D (s.q (ι _ x * ι _ y)) = ⁅F.anchor D x, F.anchor D y⁆ := by
  rw [hs.anchor_q, letter_ι]

/-- The brackets with more than `F.length + 1` inputs vanish, because the total module is zero in
all degrees outside of `-F.length, …, -1`. -/
theorem q_eq_zero_of_length_lt (s : PreLInfAlgebroid (F.gradedModule k)) {n : ℕ}
    (hn : F.length + 1 < n) {c : GSym (F.gradedModule k).gr}
    (hc : c ∈ ar (F.gradedModule k).gr n) : s.q c = 0 := by
  have h : ar (F.gradedModule k).gr n ≤ LinearMap.ker s.q :=
    Submodule.span_le.2 fun c ⟨l, hl, hln⟩ ↦ by
      have hln : l.length = n := by simpa using hln
      rcases eq_zero_or_sum_le_of_word (fun _ ↦ F.degreePart_eq_bot_of_nonneg k) hl with rfl | h
      · exact zero_mem _
      · have := s.isHomog_q _ c (hl.mem_wt fun i ↦ i)
        rw [List.map_id'] at this
        exact (Submodule.eq_bot_iff _).1 (F.degreePart_eq_bot_of_lt k (by lia)) _ this
  exact h hc

end FreeComplex

end Resolution
