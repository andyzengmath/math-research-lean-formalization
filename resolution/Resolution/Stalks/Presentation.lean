module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Resolution.Stalks.Modules
import Resolution.Algebra.Schanuel

/-!
# Finite resolutions of modules over a sheaf of commutative rings

Let `𝓡` be a presheaf of commutative rings on a topological space `X`, let `𝓜` be a presheaf of
modules over `𝓡`, and let `p` be a point of `X` at which the stalk of `𝓡` is a local ring. Lemma 2.2
of the paper, which is stated there for sheaves, says the following. Let `𝓜` have a resolution of
length `m` by locally free modules of finite rank, and let `φ` be a surjection from a locally free
module of finite rank onto `𝓜`. Then on a neighborhood of `p` the kernel of `φ` has such a
resolution of length at most `max (m - 1) 0`, and hence `φ` extends to such a resolution of `𝓜` of
length at most `max m 1`.

* `IsFreeResolution ε d` says that a sequence `⋯ → 𝓡^{r₁} → 𝓡^{r₀} → 𝓜 → 0` on an open set is exact.
  The homomorphisms are given by sections `ε` of `𝓜` and by matrices `d i` of sections of `𝓡`.
* `IsFreeResolution.exists_kernel` and `IsFreeResolution.exists_extension` are the two assertions of
  the lemma for free modules, in the form for matrices.
* `IsLocallyFreeResolution ε d` says that a sequence `⋯ → 𝓟₁ → 𝓟₀ → 𝓜 → 0` of presheaves of modules
  on `X` is exact and that the modules `𝓟ᵢ` are locally free of finite rank.
* `IsLocallyFreeResolution.exists_kernel` is the lemma for locally free modules.

Exactness means exactness on the stalks at all points. For sheaves this is the exactness in the
abelian category of sheaves of modules (`exact_iff_stalkLinearMap`), and `exists_resolution_kernel`
is the lemma in this category. Since only the stalks are used, the results hold for presheaves. For
a presheaf they are statements about the associated sheaf, which has the same stalks.

Let `D` be the matrix of the homomorphism `𝓡^{r₁} → 𝓡^{r₀}` in a free resolution of `𝓜`, and let a
surjection from `𝓡ᵏ` onto `𝓜` be given. Near `p` it lifts to a homomorphism from `𝓡ᵏ` to `𝓡^{r₀}`
with a matrix `A`. On the stalks at `p` the homomorphism `(x, y) ↦ D x + A y` is surjective. Since
the stalk of `𝓡` at `p` is a local ring, the kernel of this homomorphism has a finite basis, and it
is a direct summand. This is expressed by finitely many identities between matrices, and these
identities hold at all points near `p`. The components `y` of the basis generate the kernel of the
given surjection.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped Matrix

universe u

namespace Resolution

/-! ### Modules over a ring -/

section Algebra

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] {r₀ r₁ r₂ k r : Type}
  [Fintype r₁] [Fintype r₂] [Fintype k] [Fintype r]

/-- **The splitting over a local ring.** Let the columns of `D` generate the kernel of `ε`, and let
`A` be a matrix such that `ε A` is surjective. Let `L` be the matrix with the blocks `D` and `A`, so
that `L (x, y) = D x + A y`. Then the kernel of `L` has a finite basis, the columns of a matrix `K`,
and for some matrix `S` the matrix `1 - S L` is a projection onto this kernel. The matrix `T` gives
the coordinates with respect to the basis. -/
private theorem presentation_exists_splitting [Fintype r₀] [DecidableEq r₁] [DecidableEq k]
    [IsLocalRing R] {ε : (r₀ → R) →ₗ[R] M} {D : Matrix r₀ r₁ R} {A : Matrix r₀ k R}
    (ex : Function.Exact D.mulVecLin ε) (hA : Function.Surjective (ε ∘ₗ A.mulVecLin)) :
    ∃ (r : ℕ) (K : Matrix (r₁ ⊕ k) (Fin r) R) (T : Matrix (Fin r) (r₁ ⊕ k) R)
      (S : Matrix (r₁ ⊕ k) r₀ R), Matrix.fromCols D A * K = 0 ∧ T * K = 1 ∧
        K * T = 1 - S * Matrix.fromCols D A := by
  classical
  have surj : Function.Surjective (Matrix.fromCols D A).mulVecLin := fun z ↦ by
    obtain ⟨y, hy⟩ := hA (ε z)
    obtain ⟨x, hx⟩ := (ex (z - A *ᵥ y)).mp (by rw [map_sub, ← hy]; exact sub_self _)
    refine ⟨Sum.elim x y, ?_⟩
    rw [Matrix.mulVecLin_apply] at hx ⊢
    rw [Matrix.fromCols_mulVec_sumElim, hx, sub_add_cancel]
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property _ .id surj
  obtain ⟨S, rfl⟩ : ∃ S : Matrix (r₁ ⊕ k) r₀ R, S.mulVecLin = σ :=
    ⟨LinearMap.toMatrix' σ, LinearMap.mulVecLin_toMatrix' σ⟩
  obtain ⟨_, _⟩ := finite_and_free_ker surj
  set L := (Matrix.fromCols D A).mulVecLin
  let b := Module.finBasis R (LinearMap.ker L)
  let π : (r₁ ⊕ k → R) →ₗ[R] LinearMap.ker L :=
    (LinearMap.id - S.mulVecLin ∘ₗ L).codRestrict _ fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, sub_eq_zero]
      exact (LinearMap.congr_fun hσ (L x)).symm
  have split : π ∘ₗ (LinearMap.ker L).subtype = .id := by
    ext x : 2
    simp [π]
  let e := Pi.basisFun R (r₁ ⊕ k)
  let e₀ := Pi.basisFun R r₀
  have eL : LinearMap.toMatrix e e₀ L = Matrix.fromCols D A := Matrix.toMatrix'_mulVecLin _
  have eS : LinearMap.toMatrix e₀ e S.mulVecLin = S := Matrix.toMatrix'_mulVecLin _
  refine ⟨_, LinearMap.toMatrix b e (LinearMap.ker L).subtype, LinearMap.toMatrix e b π, S,
    ?_, ?_, ?_⟩
  · rw [← eL, ← LinearMap.toMatrix_comp, LinearMap.comp_ker_subtype, map_zero]
  · rw [← LinearMap.toMatrix_comp, split, LinearMap.toMatrix_id]
  · rw [← LinearMap.toMatrix_comp, LinearMap.subtype_comp_codRestrict, map_sub,
      LinearMap.toMatrix_id, LinearMap.toMatrix_comp e e₀ e, eL, eS]

/-- **The new resolution over a ring.** Let `K`, `T` and `S` be matrices as in the previous lemma.
Then the components in `Rᵏ` of the columns of `K` generate the kernel of `ε A`. Let the columns of
`D₂` generate the kernel of `D`, and let `T₁` be the first block of `T`. Then the relations between
these generators are generated by the columns of `T₁ D₂`, and `T₁ D₂` has the same kernel as
`D₂`. -/
private theorem presentation_exact_of_splitting [Fintype r₀] [DecidableEq r₁] [DecidableEq k]
    [DecidableEq r]
    {ε : (r₀ → R) →ₗ[R] M} {f : (k → R) →ₗ[R] M} {D : Matrix r₀ r₁ R} {A : Matrix r₀ k R}
    {K : Matrix (r₁ ⊕ k) r R} {T : Matrix r (r₁ ⊕ k) R} {S : Matrix (r₁ ⊕ k) r₀ R}
    {D₂ : Matrix r₁ r₂ R}
    (ex : Function.Exact D.mulVecLin ε) (ex₂ : Function.Exact D₂.mulVecLin D.mulVecLin)
    (hf : ε ∘ₗ A.mulVecLin = f) (h₁ : Matrix.fromCols D A * K = 0) (h₂ : T * K = 1)
    (h₃ : K * T = 1 - S * Matrix.fromCols D A) :
    Function.Exact K.toRows₂.mulVecLin f ∧
      Function.Exact (T.toCols₁ * D₂).mulVecLin K.toRows₂.mulVecLin ∧
        ∀ v, (T.toCols₁ * D₂) *ᵥ v = 0 ↔ D₂ *ᵥ v = 0 := by
  have lift (y : k → R) : ε (A *ᵥ y) = f y := LinearMap.congr_fun hf y
  have hD (u : r → R) : D *ᵥ (K.toRows₁ *ᵥ u) + A *ᵥ (K.toRows₂ *ᵥ u) = 0 := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
      ← Matrix.fromCols_mul_fromRows, Matrix.fromRows_toRows, h₁, Matrix.zero_mulVec]
  have hT (u : r → R) : T.toCols₁ *ᵥ (K.toRows₁ *ᵥ u) + T.toCols₂ *ᵥ (K.toRows₂ *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
      ← Matrix.fromCols_mul_fromRows, Matrix.fromRows_toRows, Matrix.fromCols_toCols, h₂,
      Matrix.one_mulVec]
  have hK (x : r₁ → R) (y : k → R) (h : D *ᵥ x + A *ᵥ y = 0) :
      K.toRows₁ *ᵥ (T.toCols₁ *ᵥ x + T.toCols₂ *ᵥ y) = x ∧
        K.toRows₂ *ᵥ (T.toCols₁ *ᵥ x + T.toCols₂ *ᵥ y) = y := by
    have : K *ᵥ (T *ᵥ Sum.elim x y) = Sum.elim x y := by
      rw [Matrix.mulVec_mulVec, h₃, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.fromCols_mulVec_sumElim, h, Matrix.mulVec_zero, Matrix.one_mulVec, sub_zero]
    rw [← Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_toCols]
    exact ⟨congrArg (· ∘ Sum.inl) this, congrArg (· ∘ Sum.inr) this⟩
  have key (v : r₂ → R) : K.toRows₁ *ᵥ ((T.toCols₁ * D₂) *ᵥ v) = D₂ *ᵥ v ∧
      K.toRows₂ *ᵥ ((T.toCols₁ * D₂) *ᵥ v) = 0 := by
    have := hK (D₂ *ᵥ v) 0 (by
      rw [Matrix.mulVec_zero, add_zero]
      exact ex₂.apply_apply_eq_zero v)
    rwa [Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec v] at this
  refine ⟨fun y ↦ ⟨fun h ↦ ?_, ?_⟩, fun u ↦ ⟨fun h ↦ ?_, ?_⟩, fun v ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨x, hx⟩ := (ex (A *ᵥ y)).mp ((lift y).trans h)
    refine ⟨_, (hK (-x) y ?_).2⟩
    rw [Matrix.mulVec_neg, ← hx, Matrix.mulVecLin_apply, neg_add_cancel]
  · rintro ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, ← lift, eq_neg_of_add_eq_zero_right (hD u), map_neg, neg_eq_zero]
    exact ex.apply_apply_eq_zero _
  · rw [Matrix.mulVecLin_apply] at h
    obtain ⟨v, hv⟩ := (ex₂ (K.toRows₁ *ᵥ u)).mp (by
      rw [Matrix.mulVecLin_apply]
      simpa [h] using hD u)
    refine ⟨v, ?_⟩
    rw [Matrix.mulVecLin_apply] at hv ⊢
    rw [← Matrix.mulVec_mulVec, hv]
    simpa [h] using hT u
  · rintro ⟨v, rfl⟩
    exact (key v).2
  · rw [← (key v).1, h, Matrix.mulVec_zero]
  · rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

end Algebra

/-! ### Free resolutions -/

section Sheaves

variable {X : TopCat.{u}} {𝓡 : X.Presheaf CommRingCat.{u}}
  {𝓜 : PresheafOfModules.{u} (𝓡 ⋙ forget₂ CommRingCat RingCat)} {V V' : Opens X} {k m : ℕ}

/-- The sequence `⋯ → 𝓡^{r₂} → 𝓡^{r₁} → 𝓡^{r₀} → 𝓜 → 0` on `V` with the ranks `rᵢ = rank i`, the
sections `ε` of `𝓜` over `V` and the matrices `d i` of sections of `𝓡` over `V` is exact on the
stalks at all points of `V`. -/
structure IsFreeResolution {rank : ℕ → ℕ} (ε : Fin (rank 0) → 𝓜.obj (op V))
    (d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.obj (op V))) : Prop where
  /-- The homomorphism from `𝓡^{r₀}` to `𝓜` is surjective. -/
  surjective (x : V) : Function.Surjective (sectionsStalkMap ε x)
  /-- The sequence is exact at `𝓡^{r₀}`. -/
  exact_zero (x : V) : Function.Exact (matrixStalkMap (d 0) x) (sectionsStalkMap ε x)
  /-- The sequence is exact at `𝓡^{rᵢ₊₁}`. -/
  exact_succ (i : ℕ) (x : V) :
    Function.Exact (matrixStalkMap (d (i + 1)) x) (matrixStalkMap (d i) x)

/-- **Kernels of surjections, free modules** (Lemma 2.2 of the paper). Let the sequence
`0 → 𝓡^{r_m} → ⋯ → 𝓡^{r₀} → 𝓜 → 0` be exact on `V`, and let `p` be a point of `V` at which the stalk
of `𝓡` is a local ring. Let the sections `f₁, …, f_k` of `𝓜` over `V` define a homomorphism from
`𝓡ᵏ` to `𝓜` that is surjective on the stalks at `p`. Then on an open neighborhood `V'` of `p` the
kernel of this homomorphism has a free resolution of length at most `max (m - 1) 0`: there are a
matrix `N` and matrices `d' i` of sections of `𝓡` over `V'` such that the sequence
`⋯ → 𝓡^{rank' 1} → 𝓡^{rank' 0} → 𝓡ᵏ → 𝓜` is exact on `V'`, and `rank' i = 0` for `i > m - 1`. The
subtraction in the statement is that of natural numbers. If `m = 0`, then the kernel is free, and
the columns of `N` are a basis. -/
theorem IsFreeResolution.exists_kernel {rank : ℕ → ℕ} {ε : Fin (rank 0) → 𝓜.obj (op V)}
    {d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.obj (op V))}
    (res : IsFreeResolution ε d) (bound : ∀ i, m < i → rank i = 0)
    {p : X} (hp : p ∈ V) [IsLocalRing (𝓡.stalk p)] (f : Fin k → 𝓜.obj (op V))
    (surj : Function.Surjective (sectionsStalkMap f ⟨p, hp⟩)) :
    ∃ (V' : Opens X) (le : V' ≤ V) (rank' : ℕ → ℕ)
      (N : Matrix (Fin k) (Fin (rank' 0)) (𝓡.obj (op V')))
      (d' : ∀ i, Matrix (Fin (rank' i)) (Fin (rank' (i + 1))) (𝓡.obj (op V'))),
      p ∈ V' ∧ (∀ i, m - 1 < i → rank' i = 0) ∧ ∀ x : V',
        Function.Exact (matrixStalkMap N x)
          (sectionsStalkMap (fun j ↦ 𝓜.map (homOfLE le).op (f j)) x) ∧
        Function.Exact (matrixStalkMap (d' 0) x) (matrixStalkMap N x) ∧
        ∀ i, Function.Exact (matrixStalkMap (d' (i + 1)) x) (matrixStalkMap (d' i) x) := by
  -- The map to `𝓜` lifts near `p` to the first module of the resolution.
  obtain ⟨U₀, hU₀, lift₀⟩ := exists_matrixStalkMap_comp_eq hp ε (res.surjective ⟨p, hp⟩) f
  obtain ⟨A₀, hA₀⟩ := lift₀ (V ⊓ U₀) inf_le_left inf_le_right
  -- The splitting over the local ring at `p`.
  obtain ⟨r, K, T, S, h₁, h₂, h₃⟩ := presentation_exists_splitting
    (D := (d 0).map (𝓡.germ V p hp).hom) (A := A₀.map (𝓡.germ (V ⊓ U₀) p ⟨hp, hU₀⟩).hom)
    (res.exact_zero ⟨p, hp⟩) ((hA₀ ⟨p, hp, hU₀⟩).symm ▸ surj)
  -- Its matrices come from sections over a neighborhood `W` of `p`.
  obtain ⟨U₁, hU₁, lift₁⟩ := exists_matrix_germ_eq K
  obtain ⟨U₂, hU₂, lift₂⟩ := exists_matrix_germ_eq T
  obtain ⟨U₃, hU₃, lift₃⟩ := exists_matrix_germ_eq S
  obtain ⟨W, le₀, hW, le₁, le₂, le₃⟩ : ∃ W ≤ V ⊓ U₀, p ∈ W ∧ W ≤ U₁ ∧ W ≤ U₂ ∧ W ≤ U₃ :=
    ⟨V ⊓ U₀ ⊓ (U₁ ⊓ (U₂ ⊓ U₃)), inf_le_left, ⟨⟨hp, hU₀⟩, hU₁, hU₂, hU₃⟩,
      fun _ h ↦ h.2.1, fun _ h ↦ h.2.2.1, fun _ h ↦ h.2.2.2⟩
  have le : W ≤ V := le₀.trans inf_le_left
  obtain ⟨K, rfl⟩ := lift₁ W hW le₁
  obtain ⟨T, rfl⟩ := lift₂ W hW le₂
  obtain ⟨S, rfl⟩ := lift₃ W hW le₃
  let D (i : ℕ) := (d i).map (𝓡.map (homOfLE le).op).hom
  let A := A₀.map (𝓡.map (homOfLE le₀).op).hom
  have eD (i : ℕ) (x : X) (hx : x ∈ W) :
      (D i).map (𝓡.germ W x hx).hom = (d i).map (𝓡.germ V x (le hx)).hom :=
    Matrix.ext fun a b ↦ 𝓡.germ_res_apply (homOfLE le) x hx (d i a b)
  have eA (x : X) (hx : x ∈ W) :
      A.map (𝓡.germ W x hx).hom = A₀.map (𝓡.germ (V ⊓ U₀) x (le₀ hx)).hom :=
    Matrix.ext fun a b ↦ 𝓡.germ_res_apply (homOfLE le₀) x hx (A₀ a b)
  have hA (x : W) : sectionsStalkMap ε ⟨x, le x.2⟩ ∘ₗ matrixStalkMap A x =
      sectionsStalkMap f ⟨x, le x.2⟩ := by
    rw [matrixStalkMap_res le₀]
    exact hA₀ ⟨x, le₀ x.2⟩
  rw [← eD 0 p hW, ← eA p hW, ← Matrix.fromCols_map] at h₁ h₃
  -- The identities between these matrices hold at all points near `p`.
  obtain ⟨V₁, hV₁, e₁⟩ := exists_forall_matrix_germ_eq hW
      (B := Matrix.fromCols (D 0) A * K) (B' := 0) <| by
    rw [Matrix.map_mul, h₁, Matrix.map_zero _ (map_zero _)]
  obtain ⟨V₂, hV₂, e₂⟩ := exists_forall_matrix_germ_eq hW (B := T * K) (B' := 1) <| by
    rw [Matrix.map_mul, h₂, Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨V₃, hV₃, e₃⟩ := exists_forall_matrix_germ_eq hW (B := K * T)
      (B' := 1 - S * Matrix.fromCols (D 0) A) <| by
    rw [Matrix.map_mul, h₃, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_mul]
  have le' : W ⊓ (V₁ ⊓ (V₂ ⊓ V₃)) ≤ W := inf_le_left
  refine ⟨W ⊓ (V₁ ⊓ (V₂ ⊓ V₃)), le'.trans le, fun | 0 => r | i + 1 => rank (i + 2),
    K.toRows₂.map (𝓡.map (homOfLE le').op).hom,
    fun
      | 0 => (T.toCols₁ * D 1).map (𝓡.map (homOfLE le').op).hom
      | i + 1 => (D (i + 2)).map (𝓡.map (homOfLE le').op).hom,
    ⟨hW, hV₁, hV₂, hV₃⟩, ?_, fun x ↦ ?_⟩
  · rintro (_ | i) hi
    · exact absurd hi (Nat.not_lt_zero _)
    · exact bound _ (by omega)
  · obtain ⟨hx, hx₁, hx₂, hx₃⟩ := x.2
    replace e₁ := e₁ x hx hx₁
    replace e₂ := e₂ x hx hx₂
    replace e₃ := e₃ x hx hx₃
    rw [Matrix.map_mul, Matrix.fromCols_map, Matrix.map_zero _ (map_zero _)] at e₁
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at e₂
    rw [Matrix.map_mul, Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_mul, Matrix.fromCols_map] at e₃
    have exD (i : ℕ) : Function.Exact (matrixStalkMap (D (i + 1)) ⟨x, hx⟩)
        (matrixStalkMap (D i) ⟨x, hx⟩) := by
      rw [matrixStalkMap_res le, matrixStalkMap_res le]
      exact res.exact_succ i ⟨x, le hx⟩
    obtain ⟨E₁, E₂, E₃⟩ := presentation_exact_of_splitting
      (D := (D 0).map (𝓡.germ W x hx).hom) (by rw [eD]; exact res.exact_zero ⟨x, le hx⟩)
      (exD 0) (hA ⟨x, hx⟩) e₁ e₂ e₃
    have mul : matrixStalkMap (T.toCols₁ * D 1) ⟨x, hx⟩ =
        ((T.map (𝓡.germ W x hx).hom).toCols₁ * (D 1).map (𝓡.germ W x hx).hom).mulVecLin :=
      congrArg Matrix.mulVecLin Matrix.map_mul
    refine ⟨?_, ?_, ?_⟩
    · rw [sectionsStalkMap_res (le'.trans le), matrixStalkMap_res le']
      exact E₁
    · rw [matrixStalkMap_res le' K.toRows₂]
      exact (matrixStalkMap_res le' (T.toCols₁ * D 1) x).trans mul ▸ E₂
    · rintro (_ | i)
      · have h := matrixStalkMap_res le' (D 2) x
        have h' := (matrixStalkMap_res le' (T.toCols₁ * D 1) x).trans mul
        exact h ▸ h' ▸ fun v ↦ (E₃ v).trans (exD 1 v)
      · exact (matrixStalkMap_res le' (D (i + 3)) x) ▸ (matrixStalkMap_res le' (D (i + 2)) x) ▸
          exD (i + 2)

/-- **Extension of surjections to free resolutions** (Lemma 2.2 of the paper, for free modules). Let
the sequence `0 → 𝓡^{r_m} → ⋯ → 𝓡^{r₀} → 𝓜 → 0` be exact on `V`, let the sections `f₁, …, f_k` of
`𝓜` over `V` define a surjection from `𝓡ᵏ` onto `𝓜` on `V`, and let `p` be a point of `V` at which
the stalk of `𝓡` is a local ring. Then on an open neighborhood `V'` of `p` this surjection is the
last map in a free resolution of `𝓜` of length at most `max m 1`. -/
theorem IsFreeResolution.exists_extension {rank : ℕ → ℕ} {ε : Fin (rank 0) → 𝓜.obj (op V)}
    {d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.obj (op V))}
    (res : IsFreeResolution ε d) (bound : ∀ i, m < i → rank i = 0)
    {p : X} (hp : p ∈ V) [IsLocalRing (𝓡.stalk p)] (f : Fin k → 𝓜.obj (op V))
    (surj : ∀ x : V, Function.Surjective (sectionsStalkMap f x)) :
    ∃ (V' : Opens X) (le : V' ≤ V) (rank' : ℕ → ℕ) (eq : rank' 0 = k)
      (d' : ∀ i, Matrix (Fin (rank' i)) (Fin (rank' (i + 1))) (𝓡.obj (op V'))),
      p ∈ V' ∧ (∀ i, max m 1 < i → rank' i = 0) ∧
        IsFreeResolution (fun j ↦ 𝓜.map (homOfLE le).op (f (j.cast eq))) d' := by
  obtain ⟨V', le, rank', N, d', hp', bound', ex⟩ := res.exists_kernel bound hp f (surj ⟨p, hp⟩)
  refine ⟨V', le, fun | 0 => k | i + 1 => rank' i, rfl, fun | 0 => N | i + 1 => d' i, hp', ?_,
    fun x ↦ ?_, fun x ↦ (ex x).1, ?_⟩
  · rintro (_ | i) hi
    · exact absurd hi (Nat.not_lt_zero _)
    · exact bound' i (by omega)
  · exact (sectionsStalkMap_res le f x).symm ▸ surj ⟨x, le x.2⟩
  · rintro (_ | i) x
    exacts [(ex x).2.1, (ex x).2.2 i]

/-- The restriction of a free resolution to a smaller open set is a free resolution. -/
theorem IsFreeResolution.res {rank : ℕ → ℕ} {ε : Fin (rank 0) → 𝓜.obj (op V)}
    {d : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.obj (op V))}
    (h : IsFreeResolution ε d) (le : V' ≤ V) :
    IsFreeResolution (𝓜 := 𝓜) (V := V') (fun i ↦ 𝓜.map (homOfLE le).op (ε i))
      fun i ↦ (d i).map (𝓡.map (homOfLE le).op).hom where
  surjective x := by
    rw [sectionsStalkMap_res le]
    exact h.surjective ⟨x, le x.2⟩
  exact_zero x := by
    rw [sectionsStalkMap_res le, matrixStalkMap_res le]
    exact h.exact_zero ⟨x, le x.2⟩
  exact_succ i x := by
    rw [matrixStalkMap_res le, matrixStalkMap_res le]
    exact h.exact_succ i ⟨x, le x.2⟩

end Sheaves

/-! ### Resolutions by locally free modules -/

section LocallyFree

variable {X : TopCat.{u}} {𝓡 : X.Presheaf CommRingCat.{u}}
  {𝓜 𝓕 : PresheafOfModules.{u} (𝓡 ⋙ forget₂ CommRingCat RingCat)}
  {𝓟 : ℕ → PresheafOfModules.{u} (𝓡 ⋙ forget₂ CommRingCat RingCat)} {m : ℕ}

/-- The sequence `⋯ → 𝓟₂ → 𝓟₁ → 𝓟₀ → 𝓜 → 0` with the homomorphisms `ε` and `d i` is a resolution of
`𝓜` by locally free modules of finite rank: it is exact on the stalks at all points of `X`. -/
structure IsLocallyFreeResolution (ε : 𝓟 0 ⟶ 𝓜) (d : ∀ i, 𝓟 (i + 1) ⟶ 𝓟 i) : Prop where
  /-- The modules `𝓟ᵢ` are locally free of finite rank. -/
  isFiniteLocallyFree (i : ℕ) : IsFiniteLocallyFree (𝓟 i)
  /-- The homomorphism from `𝓟₀` to `𝓜` is surjective. -/
  surjective (x : X) : Function.Surjective (stalkLinearMap ε x)
  /-- The sequence is exact at `𝓟₀`. -/
  exact_zero (x : X) : Function.Exact (stalkLinearMap (d 0) x) (stalkLinearMap ε x)
  /-- The sequence is exact at `𝓟ᵢ₊₁`. -/
  exact_succ (i : ℕ) (x : X) :
    Function.Exact (stalkLinearMap (d (i + 1)) x) (stalkLinearMap (d i) x)

/-- Let `A → B → C` be exact, and let `a : A' → A` be surjective and `b : B' → B` be injective. If
`f' : A' → B'` is compatible with the map from `A` to `B`, then `A' → B' → C` is exact. -/
private theorem presentation_exact_of_comm {A B C A' B' : Type*} [Zero C] {f : A → B} {g : B → C}
    {a : A' → A} {b : B' → B} {f' : A' → B'} (ex : Function.Exact f g)
    (ha : Function.Surjective a) (hb : Function.Injective b) (comm : ∀ x, b (f' x) = f (a x)) :
    Function.Exact f' (g ∘ b) := fun y ↦ by
  refine (ex (b y)).trans ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨x, rfl⟩ := ha x
    exact ⟨x, hb ((comm x).trans hx)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨a x, (comm x).symm⟩

/-- **Free resolutions near a point.** If `𝓜` has a resolution of length at most `m` by locally free
modules of finite rank, then on a neighborhood of `p` it has a resolution of length at most `m` by
free modules of finite rank. In the proof its homomorphisms are the matrices of the given ones with
respect to bases of the given modules. -/
private theorem IsLocallyFreeResolution.exists_isFreeResolution {ε : 𝓟 0 ⟶ 𝓜}
    {d : ∀ i, 𝓟 (i + 1) ⟶ 𝓟 i} (res : IsLocallyFreeResolution ε d)
    (bound : ∀ i, m < i → ∀ x, Subsingleton ↑(TopCat.Presheaf.stalk (𝓟 i).presheaf x)) (p : X) :
    ∃ (V : Opens X) (rank : ℕ → ℕ) (e : Fin (rank 0) → 𝓜.obj (op V))
      (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.obj (op V))),
      p ∈ V ∧ (∀ i, m < i → rank i = 0) ∧ IsFreeResolution e D := by
  have near (i : ℕ) : ∃ (V : Opens X) (n : ℕ) (e : Fin n → (𝓟 i).obj (op V)),
      p ∈ V ∧ IsBasisOn e ∧ (m < i → V = ⊤ ∧ n = 0) := by
    by_cases hi : m < i
    · refine ⟨⊤, 0, Fin.elim0, trivial, fun x ↦ ⟨Function.injective_of_subsingleton _,
        fun y ↦ ⟨0, ?_⟩⟩, fun _ ↦ ⟨rfl, rfl⟩⟩
      have := bound i hi x
      exact Subsingleton.elim _ _
    · obtain ⟨V, n, e, hp, he⟩ := res.isFiniteLocallyFree i p
      exact ⟨V, n, e, hp, he, fun h ↦ absurd h hi⟩
  choose V rank e hV he top using near
  -- All modules have bases over `V₀`.
  let V₀ : Opens X := ⟨⋂ i ∈ Finset.range (m + 1), (V i : Set X),
    isOpen_biInter_finset fun i _ ↦ (V i).isOpen⟩
  have hV₀ : p ∈ V₀ := Set.mem_iInter₂.mpr fun i _ ↦ hV i
  have le₀ (i : ℕ) : V₀ ≤ V i := by
    by_cases hi : m < i
    · rw [(top i hi).1]
      exact le_top
    · exact fun x hx ↦ Set.mem_iInter₂.mp hx i (Finset.mem_range.mpr (by omega))
  let b (i : ℕ) (j : Fin (rank i)) : (𝓟 i).obj (op V₀) := (𝓟 i).map (homOfLE (le₀ i)).op (e i j)
  have hb (i : ℕ) : IsBasisOn (b i) := (he i).res (le₀ i)
  -- All homomorphisms have matrices over `W`.
  choose U hU lift using fun i ↦ exists_matrixStalkMap_comp_eq hV₀ (b i)
    (hb i ⟨p, hV₀⟩).surjective fun j ↦ (d i).app (op V₀) (b (i + 1) j)
  let W : Opens X := V₀ ⊓ ⟨⋂ i ∈ Finset.range m, (U i : Set X),
    isOpen_biInter_finset fun i _ ↦ (U i).isOpen⟩
  have le : W ≤ V₀ := inf_le_left
  have matrix (i : ℕ) : ∃ D : Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.obj (op W)), ∀ x : W,
      sectionsStalkMap (b i) ⟨x, le x.2⟩ ∘ₗ matrixStalkMap D x =
        sectionsStalkMap (fun j ↦ (d i).app (op V₀) (b (i + 1) j)) ⟨x, le x.2⟩ := by
    by_cases hi : i < m
    · exact lift i W le fun x hx ↦ Set.mem_iInter₂.mp hx.2 i (Finset.mem_range.mpr hi)
    · have : IsEmpty (Fin (rank (i + 1))) := by
        rw [(top (i + 1) (by omega)).2]
        infer_instance
      exact ⟨0, fun x ↦ LinearMap.ext fun v ↦ by rw [Subsingleton.elim v 0, map_zero, map_zero]⟩
  choose D hD using matrix
  have comm (i : ℕ) (x : W) : sectionsStalkMap (b i) ⟨x, le x.2⟩ ∘ₗ matrixStalkMap (D i) x =
      stalkLinearMap (d i) x ∘ₗ sectionsStalkMap (b (i + 1)) ⟨x, le x.2⟩ :=
    (hD i x).trans (stalkLinearMap_comp_sectionsStalkMap (d i) (b (i + 1)) ⟨x, le x.2⟩).symm
  have aug (x : W) : sectionsStalkMap (fun j ↦ 𝓜.map (homOfLE le).op (ε.app (op V₀) (b 0 j))) x =
      stalkLinearMap ε x ∘ₗ sectionsStalkMap (b 0) ⟨x, le x.2⟩ :=
    (sectionsStalkMap_res le _ x).trans
      (stalkLinearMap_comp_sectionsStalkMap ε (b 0) ⟨x, le x.2⟩).symm
  refine ⟨W, rank, fun j ↦ 𝓜.map (homOfLE le).op (ε.app (op V₀) (b 0 j)), D,
    ⟨hV₀, Set.mem_iInter₂.mpr fun i _ ↦ hU i⟩, fun i hi ↦ (top i hi).2,
    fun x ↦ ?_, fun x ↦ ?_, fun i x ↦ ?_⟩
  · rw [aug]
    exact (res.surjective x).comp (hb 0 _).surjective
  · rw [aug, LinearMap.coe_comp]
    exact presentation_exact_of_comm (res.exact_zero x) (hb 1 ⟨x, le x.2⟩).surjective
      (hb 0 ⟨x, le x.2⟩).injective (LinearMap.congr_fun (comm 0 x))
  · rw [← Function.Injective.comp_exact_iff_exact (hb i ⟨x, le x.2⟩).injective, comm,
      LinearMap.coe_comp]
    exact presentation_exact_of_comm (res.exact_succ i x) (hb (i + 2) ⟨x, le x.2⟩).surjective
      (hb (i + 1) ⟨x, le x.2⟩).injective (LinearMap.congr_fun (comm (i + 1) x))

/-- **Kernels of surjections onto modules with a finite resolution** (Lemma 2.2 of the paper). Let
the sequence `0 → 𝓟_m → ⋯ → 𝓟₀ → 𝓜 → 0` of modules over `𝓡` be exact, where the modules `𝓟ᵢ` are
locally free of finite rank, and let the stalk of `𝓡` at the point `p` be a local ring. Let `φ` be a
homomorphism to `𝓜` from a locally free module `𝓕` of finite rank, and let `φ` be surjective on the
stalks at `p`. Then on an open neighborhood `V` of `p` the kernel of `φ` has a free resolution of
length at most `max (m - 1) 0`: there are sections `g` of `𝓕` over `V` and matrices `D i` of
sections of `𝓡` over `V` such that the sequence `⋯ → 𝓡^{rank 1} → 𝓡^{rank 0} → 𝓕 → 𝓜` is exact on
`V`, and `rank i = 0` for `i > m - 1`. Hence a surjection `φ` extends to a resolution of `𝓜` on `V`
of length at most `max m 1`. The subtraction in the statement is that of natural numbers.

The space `X` is the neighborhood of `p` on which the resolution and `φ` are given. That the modules
`𝓟ᵢ` with `i > m` are zero is expressed by their stalks. -/
theorem IsLocallyFreeResolution.exists_kernel {ε : 𝓟 0 ⟶ 𝓜} {d : ∀ i, 𝓟 (i + 1) ⟶ 𝓟 i}
    (res : IsLocallyFreeResolution ε d)
    (bound : ∀ i, m < i → ∀ x, Subsingleton ↑(TopCat.Presheaf.stalk (𝓟 i).presheaf x))
    (free : IsFiniteLocallyFree 𝓕) (φ : 𝓕 ⟶ 𝓜) (p : X) [IsLocalRing (𝓡.stalk p)]
    (surj : Function.Surjective (stalkLinearMap φ p)) :
    ∃ (V : Opens X) (rank : ℕ → ℕ) (g : Fin (rank 0) → 𝓕.obj (op V))
      (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (𝓡.obj (op V))),
      p ∈ V ∧ (∀ i, m - 1 < i → rank i = 0) ∧ ∀ x : V,
        Function.Exact (sectionsStalkMap g x) (stalkLinearMap φ x) ∧
        Function.Exact (matrixStalkMap (D 0) x) (sectionsStalkMap g x) ∧
        ∀ i, Function.Exact (matrixStalkMap (D (i + 1)) x) (matrixStalkMap (D i) x) := by
  obtain ⟨V₁, rank, e, D, hp₁, bound₁, res₁⟩ := res.exists_isFreeResolution bound p
  obtain ⟨V₂, k, b, hp₂, hb⟩ := free p
  let b' (j : Fin k) : 𝓕.obj (op (V₁ ⊓ V₂)) := 𝓕.map (homOfLE inf_le_right).op (b j)
  have hb' : IsBasisOn b' := hb.res inf_le_right
  have comp (x : ↥(V₁ ⊓ V₂)) := stalkLinearMap_comp_sectionsStalkMap φ b' x
  obtain ⟨V, le, rank', N, D', hV, bound', ex⟩ := (res₁.res inf_le_left).exists_kernel bound₁
    ⟨hp₁, hp₂⟩ (fun j ↦ φ.app (op (V₁ ⊓ V₂)) (b' j)) <| by
      rw [← comp]
      exact surj.comp (hb' ⟨p, hp₁, hp₂⟩).surjective
  let c (j : Fin k) : 𝓕.obj (op V) := 𝓕.map (homOfLE le).op (b' j)
  have hc : IsBasisOn c := hb'.res le
  refine ⟨V, rank', fun a ↦ ∑ j, N j a • c j, D', hV, bound', fun x ↦ ?_⟩
  obtain ⟨ex₁, ex₂, ex₃⟩ := ex x
  rw [← sectionsStalkMap_comp_matrixStalkMap]
  refine ⟨fun y ↦ ?_, ?_, ex₃⟩
  · obtain ⟨z, rfl⟩ := (hc x).surjective y
    have h := ex₁ z
    rw [sectionsStalkMap_res le, ← comp ⟨x, le x.2⟩, ← sectionsStalkMap_res le b' x] at h
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, (hc x).injective hu⟩
  · exact (Function.Injective.comp_exact_iff_exact (hc x).injective).mpr ex₂

end LocallyFree

end Resolution
