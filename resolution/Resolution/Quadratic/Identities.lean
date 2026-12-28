module

public import Resolution.Quadratic.Model

/-!
# The dg Lie algebroid of a quadratic form on a bundle

The operations of `Resolution.Quadratic.Model` form a strict dg Lie algebroid on the exterior powers
of degree at least two (Proposition 9.3 of the paper).

Let `c` be the contraction with `B(ξ, ·)`, and `{·, ·}` the bracket defined by the form. The anchor
of an element `a` of degree two acts on the coefficients by a derivation `X`, and
`X (c x) = {c a, x} + c (X x)` for all `x`. This formula implies that the anchor is a morphism of
Lie algebras and that the differential is a derivation of the bracket, for elements with arbitrary
coefficients. The graded Jacobi identity then follows from the one for `{·, ·}`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped Matrix

namespace Resolution

namespace QuadraticData

variable {𝕜 R : Type} [CommRing 𝕜] [CommRing R] [Algebra 𝕜 R] {n : ℕ} (A : QuadraticData 𝕜 R n)

/-- The commutator of two vertical derivations is the vertical derivation whose components are the
derivatives of the components. -/
private theorem lie_field_field (v w : Fin n → R) : ⁅A.field v, A.field w⁆ =
    A.field ((fun j ↦ A.field v (w j)) - fun j ↦ A.field w (v j)) := by
  ext h
  have comm : ∑ j, w j * A.field v (A.vertical j h) = ∑ j, v j * A.field w (A.vertical j h) := by
    simp only [field_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h0 : A.vertical i (A.vertical j h) - A.vertical j (A.vertical i h) = 0 := by
      rw [← Derivation.commutator_apply, A.vertical_comm, zero_apply]
    rw [mul_left_comm, sub_eq_zero.1 h0]
  rw [Derivation.commutator_apply, A.field_apply w h, A.field_apply v h, map_sum, map_sum,
    field_apply]
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  rw [comm, add_sub_add_left_eq_sub]
  simp only [mul_comm]

/-- The Leibniz rule for the contraction with `B(ξ, ·)` along the anchor of an element of degree
two. -/
private theorem onCoefficients_anchor_contraction {a : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^2 (Fin n → R)) (x : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients (A.anchor a) (A.contraction x) =
      bigBracket A.form (A.contraction a) x + A.contraction (onCoefficients (A.anchor a) x) := by
  -- the contraction of `a` is a vector, and its components are those of the anchor
  obtain ⟨v, hv, hX⟩ : ∃ v, A.contraction a = ExteriorAlgebra.ι R v ∧ A.anchor a = A.field v :=
    ⟨_, sub_eq_zero.1 (A.differential_eq_zero ha), rfl⟩
  have h : (fun i ↦ A.field v (A.gradient i)) = v ᵥ* A.form := funext fun i ↦ A.field_gradient v i
  rw [hX, hv, contraction, onCoefficients_contractLeft, bigBracket_ι, h]

/-- The contraction with `B(ξ, ·)` is a graded derivation of the bracket defined by the form. -/
private theorem contraction_bigBracket {k : ℕ} {a : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(k + 2) (Fin n → R)) (b : ExteriorAlgebra R (Fin n → R)) :
    A.contraction (bigBracket A.form a b) =
      bigBracket A.form (A.contraction a) b +
        (-1 : R) ^ k • bigBracket A.form a (A.contraction b) := by
  rw [contraction, contractLeft_bigBracket _ _ ha, pow_add, neg_one_sq, mul_one]

/-- The bracket defined by the form is skew for the contraction of an element of degree two. -/
private theorem bigBracket_contraction {k : ℕ} {a b : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(k + 2) (Fin n → R)) (hb : b ∈ ⋀[R]^2 (Fin n → R)) :
    (-1 : R) ^ k • bigBracket A.form a (A.contraction b) =
      -bigBracket A.form (A.contraction b) a := by
  have hc : A.contraction b ∈ ⋀[R]^1 (Fin n → R) := contractLeft_mem _ hb
  rw [bigBracket_skew A.symm ha hc, neg_neg, mul_one, pow_add, neg_one_sq, mul_one]

/-- The anchor is compatible with the brackets of elements of degree two. -/
private theorem anchor_bracket_two {a b : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^2 (Fin n → R)) (hb : b ∈ ⋀[R]^2 (Fin n → R)) :
    A.anchor (A.bracket a b) = ⁅A.anchor a, A.anchor b⁆ := by
  have h : A.contraction (A.bracket a b) =
      onCoefficients (A.anchor a) (A.contraction b) -
        onCoefficients (A.anchor b) (A.contraction a) := by
    rw [A.onCoefficients_anchor_contraction ha, A.onCoefficients_anchor_contraction hb,
      bracket_apply, map_sub, map_add, A.contraction_bigBracket (k := 0) ha,
      A.bigBracket_contraction (k := 0) ha hb]
    abel
  change A.field (ExteriorAlgebra.ιInv (A.contraction (A.bracket a b))) =
    ⁅A.field (ExteriorAlgebra.ιInv (A.contraction a)),
      A.field (ExteriorAlgebra.ιInv (A.contraction b))⁆
  rw [h, map_sub, ιInv_onCoefficients, ιInv_onCoefficients, lie_field_field]
  rfl

/-- The anchor is a morphism of Lie algebras. -/
theorem anchor_bracket {a b : ExteriorAlgebra R (Fin n → R)} (ha : a ∈ exteriorTail R n)
    (hb : b ∈ exteriorTail R n) : A.anchor (A.bracket a b) = ⁅A.anchor a, A.anchor b⁆ := by
  rw [exteriorTail] at ha hb
  induction ha using Submodule.iSup_induction' with
  | zero => simp
  | add a a' _ _ h h' => rw [map_add, AddMonoidHom.add_apply, map_add, h, h', map_add, add_lie]
  | mem i a ha =>
    induction hb using Submodule.iSup_induction' with
    | zero => simp
    | add b b' _ _ h h' => rw [map_add, map_add, h, h', map_add, lie_add]
    | mem j b hb =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact A.anchor_bracket_two ha hb
        · rw [A.anchor_eq_zero (by lia) (A.bracket_mem ha hb), A.anchor_eq_zero (by lia) hb,
            lie_zero]
      · rw [A.anchor_eq_zero (by lia) (A.bracket_mem ha hb), A.anchor_eq_zero (by lia) ha,
          zero_lie]

/-- In exterior degree at least three the differential is the contraction with `B(ξ, ·)`. -/
private theorem differential_eq_contraction_of_le {k : ℕ} (hk : 3 ≤ k)
    {a : ExteriorAlgebra R (Fin n → R)} (ha : a ∈ ⋀[R]^k (Fin n → R)) :
    A.differential a = A.contraction a := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact A.differential_eq_contraction ha

/-- The differential is a derivation of the bracket. -/
theorem differential_bracket {i : ℕ} {a b : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(i + 2) (Fin n → R)) (hb : b ∈ exteriorTail R n) :
    A.differential (A.bracket a b) =
      A.bracket (A.differential a) b + (-1 : R) ^ i • A.bracket a (A.differential b) := by
  rw [exteriorTail] at hb
  induction hb using Submodule.iSup_induction' with
  | zero => simp
  | add b b' _ _ h h' =>
    simp only [map_add, h, h', smul_add]
    abel
  | mem j b hb =>
    have hab := A.bracket_mem ha hb
    have hda := A.anchor_differential a
    have hdb := A.anchor_differential b
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [A.differential_eq_zero ha, map_zero, AddMonoidHom.zero_apply, zero_add, pow_zero,
        one_smul]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [A.differential_eq_zero hb, map_zero, A.differential_eq_zero hab]
      · -- the anchor of `b` vanishes
        rw [A.differential_eq_contraction_of_le (by lia) hab, bracket_apply, bracket_apply, hdb,
          A.anchor_eq_zero (by lia) hb, A.differential_eq_contraction_of_le (by lia) hb,
          onCoefficients_zero, sub_zero, sub_zero, map_add, A.contraction_bigBracket ha,
          A.onCoefficients_anchor_contraction ha, pow_zero, one_smul]
        abel
    · rw [A.differential_eq_contraction_of_le (by lia) hab]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · -- the anchor of `a` vanishes
        rw [A.differential_eq_zero hb, map_zero, smul_zero, add_zero, bracket_apply, bracket_apply,
          hda, A.anchor_eq_zero (by lia) ha, A.differential_eq_contraction_of_le (by lia) ha,
          onCoefficients_zero, add_zero, add_zero, map_sub, A.contraction_bigBracket ha,
          A.bigBracket_contraction ha hb, A.onCoefficients_anchor_contraction hb]
        abel
      · -- the anchors of `a` and `b` vanish
        simp only [bracket_apply, hda, hdb, A.anchor_eq_zero (by lia) ha,
          A.anchor_eq_zero (by lia) hb, onCoefficients_zero, add_zero, sub_zero]
        rw [A.differential_eq_contraction_of_le (by lia) ha,
          A.differential_eq_contraction_of_le (by lia) hb, A.contraction_bigBracket ha]

/-- The anchors act by derivations of the bracket defined by the form. -/
private theorem onCoefficients_anchor_bigBracket (a x y : ExteriorAlgebra R (Fin n → R)) :
    onCoefficients (A.anchor a) (bigBracket A.form x y) =
      bigBracket A.form (onCoefficients (A.anchor a) x) y +
        bigBracket A.form x (onCoefficients (A.anchor a) y) :=
  onCoefficients_bigBracket _ (A.field_form _) x y

/-- The graded Jacobi identity. -/
theorem bracket_jacobi {i j : ℕ} {a b c : ExteriorAlgebra R (Fin n → R)}
    (ha : a ∈ ⋀[R]^(i + 2) (Fin n → R)) (hb : b ∈ ⋀[R]^(j + 2) (Fin n → R))
    (hc : c ∈ exteriorTail R n) :
    A.bracket a (A.bracket b c) =
      A.bracket (A.bracket a b) c + (-1 : R) ^ (i * j) • A.bracket b (A.bracket a c) := by
  have ha' := exteriorPower_le_exteriorTail R n (Nat.le_add_left 2 i) ha
  have hb' := exteriorPower_le_exteriorTail R n (Nat.le_add_left 2 j) hb
  have hs : (-1 : R) ^ ((i + 2) * (j + 2)) = (-1) ^ (i * j) := by
    rw [show (i + 2) * (j + 2) = i * j + 2 * (i + j + 2) by ring, pow_add,
      Even.neg_one_pow (even_two_mul _), mul_one]
  have hJ := bigBracket_jacobi A.symm ha hb c
  have hS : (-1 : R) ^ (i * j) • bigBracket A.form b (onCoefficients (A.anchor c) a) =
      -bigBracket A.form (onCoefficients (A.anchor c) a) b := by
    rw [bigBracket_skew A.symm hb (onCoefficients_mem (A.anchor c) ha), neg_neg,
      mul_comm (j + 2), hs]
  rw [hs] at hJ
  rw [A.bracket_apply a, A.bracket_apply (A.bracket a b), A.bracket_apply b (A.bracket a c),
    A.anchor_bracket hb' hc, A.anchor_bracket ha' hb', A.anchor_bracket ha' hc]
  -- the sign is one, or the anchors of `a` and `b` vanish
  have key : (-1 : R) ^ (i * j) = 1 ∨ A.anchor a = 0 ∧ A.anchor b = 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact .inl (by rw [zero_mul, pow_zero])
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact .inl (by rw [mul_zero, pow_zero])
    · exact .inr ⟨A.anchor_eq_zero (by lia) ha, A.anchor_eq_zero (by lia) hb⟩
  rcases key with h | ⟨h, h'⟩
  · simp only [bracket_apply, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      onCoefficients_lie, onCoefficients_anchor_bigBracket]
    rw [h, one_smul] at hJ hS
    rw [h, one_smul, hJ, hS]
    abel
  · simp only [bracket_apply, h, h', zero_lie, onCoefficients_zero, add_zero, sub_zero,
      map_sub, onCoefficients_anchor_bigBracket, smul_sub, hJ, hS]
    abel

/-- **The dg Lie algebroid of a quadratic form** (Proposition 9.3): the exterior powers `⋀ⁱ⁺²` in
degree `-i`, with the contraction with `B(ξ, ·)` as differential. -/
def algebroid : StrictDGLieAlgebroid 𝕜 R (exteriorTail R n) where
  part i := (⋀[R]^(i + 2) (Fin n → R)).comap (exteriorTail R n).subtype
  isInternal := isInternal_exteriorTail R n
  d := A.differential.restrict fun _ ha ↦ A.differential_mem_exteriorTail ha
  bracket := AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk'
    (fun b ↦ ⟨A.bracket a b, A.bracket_mem_exteriorTail a.2 b.2⟩)
      fun b b' ↦ Subtype.ext (map_add (A.bracket a) _ _))
    fun a a' ↦ by
      ext b
      exact congrArg (· (b : ExteriorAlgebra R (Fin n → R))) (map_add A.bracket _ _)
  anchor := A.anchor ∘ₗ (exteriorTail R n).subtype
  d_mem {i a} ha := by
    have ha : (a : ExteriorAlgebra R (Fin n → R)) ∈ ⋀[R]^(i + 3) (Fin n → R) := ha
    change A.differential a ∈ ⋀[R]^(i + 2) (Fin n → R)
    rw [A.differential_eq_contraction ha]
    exact contractLeft_mem _ ha
  d_zero ha := Subtype.ext (A.differential_eq_zero ha)
  d_d a := Subtype.ext (A.differential_differential a)
  bracket_mem ha hb := A.bracket_mem ha hb
  anchor_zero {i _} ha := A.anchor_eq_zero (k := i + 1 + 2) (by lia) ha
  skew ha hb := Subtype.ext (A.bracket_skew ha hb)
  jacobi ha hb c := Subtype.ext (A.bracket_jacobi ha hb c.2)
  leibniz a h b := Subtype.ext (A.bracket_smul a h b)
  d_bracket ha b := Subtype.ext (A.differential_bracket ha b.2)
  anchor_bracket a b := A.anchor_bracket a.2 b.2
  anchor_d a := A.anchor_differential a

@[simp] theorem coe_algebroid_d (a : exteriorTail R n) :
    (A.algebroid.d a : ExteriorAlgebra R (Fin n → R)) = A.differential a := rfl

@[simp] theorem coe_algebroid_bracket (a b : exteriorTail R n) :
    (A.algebroid.bracket a b : ExteriorAlgebra R (Fin n → R)) = A.bracket a b := rfl

@[simp] theorem algebroid_anchor (a : exteriorTail R n) : A.algebroid.anchor a = A.anchor a := rfl

end QuadraticData

end Resolution
