module

public import CohesiveK.FullConnection
public import CohesiveK.BoundedMaps

/-!
# Shifts and the sign in the cone convention

For an odd shift j the complex in degree n uses the old degree n+j.
The differential changes sign. In particular a closed entry of degree one out
of G is a closed degree-zero map out of G[-1].
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open LinearMap Module TensorProduct

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  (E : Bounded A) {j : ℤ}

/-- The shifted grading with zero differential, before installing the connection. -/
abbrev shiftedCarrier (hj : Odd j) : Bounded A :=
  bare A ⟨{
    V := E.V
    piece n := E.M.piece (n + j)
    support := E.M.support.image (· - j)
    bounded n hn := E.M.bounded _ fun h ↦ hn (Finset.mem_image.mpr ⟨_, h, add_sub_cancel_right _ _⟩)
    spans p hp := E.M.spans p fun n ↦ by simpa using hp (n - j)
    proj n := E.M.proj (n + j)
    proj_on n m x hx := by rw [E.M.proj_on _ _ _ hx]; simp
    sign := -E.M.sign
    sign_on n x hx := by
      rw [LinearMap.neg_apply, E.M.sign_on _ _ hx, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
        hj.neg_one_zpow, mul_neg_one, neg_smul, neg_neg]
    δ := 0
    X := 0
    Y := 0
    δ_mem _ _ _ := zero_mem _
    X_mem _ _ _ := zero_mem _
    Y_mem _ _ _ := zero_mem _
    δ_sq _ := rfl
    horizontal _ := rfl
    curvature _ := by simp }, rfl, rfl⟩

theorem shifted_piece (hj : Odd j) (n : ℤ) :
    (E.shiftedCarrier hj).piece n = E.piece (n + j) := by
  ext v
  change (_ ∈ E.M.piece (n + j) ∧ ∀ a,
    A.component a v.2 ∈ E.M.piece (n - 1 - A.drop a + j)) ↔
    (_ ∈ E.M.piece (n + j) ∧ ∀ a, A.component a v.2 ∈ E.M.piece (n + j - 1 - A.drop a))
  simp only [show ∀ a, n - 1 - (A.drop a : ℤ) + j = n + j - 1 - A.drop a from fun _ ↦ by omega]

theorem shifted_parity (hj : Odd j) (x : E.Space) :
    (E.shiftedCarrier hj).parity x = -E.parity x := by
  refine Prod.ext rfl ?_
  apply A.ext
  intro a
  change A.component a ((E.shiftedCarrier hj).sign x.2) = A.component a (-E.sign x.2)
  rw [component_sign, map_neg, component_sign]
  exact smul_neg _ _

theorem shifted_differential (hj : Odd j) :
    (E.shiftedCarrier hj).Differential (-E.total) := by
  constructor
  · intro n v hv
    rw [E.shifted_piece] at hv
    rw [E.shifted_piece, LinearMap.neg_apply, add_right_comm]
    exact neg_mem (E.total_degree _ v hv)
  · intro v p
    rw [E.shifted_parity]
    change -E.total (E.act v p) = E.act (-E.total v) p + E.act (-E.parity v) (A.d p)
    rw [signed_rule, act_neg, act_neg, neg_add]
  · intro v
    simp [E.square_zero]

/-- The signed shift of the full connection. -/
abbrev shift (hj : Odd j) : Bounded A := (E.shifted_differential hj).recover

theorem shift_total (hj : Odd j) : (E.shift hj).total = -E.total :=
  (E.shifted_differential hj).recover_total

theorem shift_piece (hj : Odd j) (n : ℤ) : (E.shift hj).piece n = E.piece (n + j) :=
  E.shifted_piece hj n

theorem shift_δ (hj : Odd j) (x : E.V) :
    (E.shift hj).M.δ x = -E.M.δ x := rfl

variable {E} {F : Bounded A}

theorem closed_one_iff (f : E.Space →ₗ[k] F.Space) :
    ClosedOne E F f ↔ Closed (E.shift odd_neg_one) F f := by
  constructor
  · intro h
    refine ⟨?_, h.linear, ?_⟩
    · intro n v hv
      rw [shift_piece] at hv
      simpa using h.degree _ _ hv
    · intro v
      rw [shift_total, LinearMap.neg_apply, map_neg]
      exact eq_neg_of_add_eq_zero_left (h.comm v)
  · intro h
    refine ⟨?_, h.linear, ?_⟩
    · intro n v hv
      have he : v ∈ (E.shift odd_neg_one).piece (n + 1) := by rw [shift_piece]; simpa
      simpa using h.degree _ _ he
    · intro v
      rw [h.comm, shift_total, LinearMap.neg_apply, map_neg, neg_add_cancel]

theorem Closed.asEntry {f : E.Space →ₗ[k] F.Space} (h : Closed E F f) :
    ClosedOne (E.shift odd_one) F f := by
  refine ⟨?_, h.linear, ?_⟩
  · intro n v hv
    rw [shift_piece] at hv
    simpa using h.degree _ _ hv
  · intro v
    rw [h.comm, shift_total, LinearMap.neg_apply, map_neg, add_neg_cancel]

end CohesiveK.Bounded
