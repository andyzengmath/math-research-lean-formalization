module

public import EndpointMatrices.Lifting
public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The Taylor map on `K₁`

The group `K₁(R)` is the abelianization of the stable general linear group `GL(R)`, the union of the
groups `GL_n(R)`. Every element of `K₁(R)` is the class of an invertible matrix of some finite size
(`KOne.exists_eq_cls`). The first part of Corollary 5.5, which says that the Taylor map is
surjective on `K₁`, therefore follows from Theorem 5.2.
-/

@[expose] public section

open Set PowerSeries

namespace EndpointMatrices

universe u v

/-- For `m ≤ n`, the indices of a block matrix with diagonal blocks of the sizes `m` and `n - m` are
the numbers below `n`. -/
def blockIndexEquiv {m n : ℕ} (h : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))

theorem val_blockIndexEquiv_inl {m n : ℕ} (h : m ≤ n) (i : Fin m) :
    (blockIndexEquiv h (.inl i) : ℕ) = i := rfl

theorem val_blockIndexEquiv_inr {m n : ℕ} (h : m ≤ n) (i : Fin (n - m)) :
    (blockIndexEquiv h (.inr i) : ℕ) = m + i := rfl

/-- For `m ≤ n`, the homomorphism `M_m(R) → M_n(R)` of multiplicative monoids which sends `M` to
`diag(M, 1)`. -/
def stabilizeMatrix {R : Type u} [Ring R] {m n : ℕ} (h : m ≤ n) :
    Matrix (Fin m) (Fin m) R →* Matrix (Fin n) (Fin n) R where
  toFun M := (Matrix.fromBlocks M 0 0 1).submatrix (blockIndexEquiv h).symm (blockIndexEquiv h).symm
  map_one' := by rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  map_mul' M N := by
    rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
    simp

/-- For `m ≤ n`, the homomorphism `GL_m(R) → GL_n(R)` which sends `g` to `diag(g, 1)`. -/
def stabilize {R : Type u} [Ring R] {m n : ℕ} (h : m ≤ n) :
    GL (Fin m) R →* GL (Fin n) R :=
  Units.map (stabilizeMatrix h)

theorem stabilize_apply {R : Type u} [Ring R] {m n : ℕ} (h : m ≤ n) (g : GL (Fin m) R)
    (i j : Fin n) :
    (stabilize h g).1 i j = if hij : (i : ℕ) < m ∧ (j : ℕ) < m then g.1 ⟨i, hij.1⟩ ⟨j, hij.2⟩ else
      if i = j then 1 else 0 := by
  obtain ⟨i, rfl⟩ := (blockIndexEquiv h).surjective i
  obtain ⟨j, rfl⟩ := (blockIndexEquiv h).surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [stabilize, stabilizeMatrix, val_blockIndexEquiv_inl, val_blockIndexEquiv_inr,
      Matrix.one_apply]

instance {R : Type u} [Ring R] :
    DirectedSystem (fun n : ℕ ↦ GL (Fin n) R) (fun _ _ h ↦ stabilize (R := R) h) where
  map_self := by
    intro n g
    ext i j
    simp [stabilize_apply]
  map_map := by
    intro n m k hkm hmn g
    ext i j
    simp only [stabilize_apply]
    split_ifs <;> grind

/-- The stable general linear group `GL(R)`, the union of the groups `GL_n(R)`. -/
abbrev StableGL (R : Type u) [Ring R] : Type u :=
  DirectLimit (fun n : ℕ ↦ GL (Fin n) R) (fun _ _ h ↦ stabilize (R := R) h)

/-- The group `K₁(R)`: the abelianization of `GL(R)`, written additively. -/
abbrev KOne (R : Type u) [Ring R] : Type u := Additive (Group.Abelianization (StableGL R))

theorem stabilize_map {R : Type u} [Ring R] {S : Type v} [Ring S] (f : R →+* S) {m n : ℕ}
    (h : m ≤ n) (g : GL (Fin m) R) :
    stabilize h (Units.map f.mapMatrix.toMonoidHom g) =
      Units.map f.mapMatrix.toMonoidHom (stabilize h g) := by
  ext i j
  simp [stabilize_apply, apply_dite f, apply_ite f]

/-- Functoriality of `GL(R)`: a ring homomorphism is applied to the entries of a matrix. -/
def StableGL.map {R : Type u} [Ring R] {S : Type v} [Ring S] (f : R →+* S) :
    StableGL R →* StableGL S where
  toFun := DirectLimit.map _ _ (fun _ ↦ Units.map f.mapMatrix.toMonoidHom) fun _ _ ↦ stabilize_map f
  map_one' := by
    rw [DirectLimit.one_def 0, DirectLimit.one_def 0, DirectLimit.map_def, map_one]
  map_mul' := by
    refine DirectLimit.induction₂ _ fun n g g' ↦ ?_
    rw [DirectLimit.mul_def]
    simp only [DirectLimit.map_def, map_mul]
    rw [DirectLimit.mul_def]

namespace KOne

/-- The class in `K₁(R)` of an invertible matrix. -/
noncomputable def cls {R : Type u} [Ring R] {n : ℕ} (g : GL (Fin n) R) : KOne R :=
  Additive.ofMul (Group.Abelianization.of (⟦⟨n, g⟩⟧ : StableGL R))

/-- Every element of `K₁(R)` is the class of an invertible matrix. -/
theorem exists_eq_cls {R : Type u} [Ring R] (x : KOne R) :
    ∃ (n : ℕ) (g : GL (Fin n) R), x = cls g := by
  obtain ⟨y, hy⟩ := Group.Abelianization.surjective_of (StableGL R) x.toMul
  obtain ⟨n, g, rfl⟩ := DirectLimit.exists_eq_mk _ y
  exact ⟨n, g, hy.symm⟩

/-- Functoriality of `K₁`: a ring homomorphism is applied to the entries of a matrix. -/
noncomputable def map {R : Type u} [Ring R] {S : Type v} [Ring S] (f : R →+* S) :
    KOne R →+ KOne S :=
  (Group.Abelianization.map (StableGL.map f)).toAdditive

theorem map_cls {R : Type u} [Ring R] {S : Type v} [Ring S] (f : R →+* S) {n : ℕ}
    (g : GL (Fin n) R) : map f (cls g) = cls (Units.map f.mapMatrix.toMonoidHom g) :=
  rfl

end KOne

variable {ι : Type*} {a b : ι → ℝ}

/-- The first part of **Corollary 5.5**: the Taylor map is surjective on `K₁`. -/
theorem kOne_map_endpointTaylor_surjective (h : ∀ i, a i < b i) :
    Function.Surjective (KOne.map (endpointTaylor h)) := by
  intro x
  obtain ⟨n, U, rfl⟩ := KOne.exists_eq_cls x
  obtain ⟨G, rfl⟩ := generalLinearGroup_map_endpointTaylor_surjective h n U
  exact ⟨KOne.cls G, KOne.map_cls _ G⟩

end EndpointMatrices
