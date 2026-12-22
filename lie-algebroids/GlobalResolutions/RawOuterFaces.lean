module

public import GlobalResolutions.RawCochains
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The full and inner differentials in equation (9.7)

In one frame, the edge cochain is the identity on every edge. The
alternating sum defining the full differential includes the two outer
faces. We compare the differentials on the convolution ring of Section 7.
-/

open CategoryTheory
open scoped Simplicial

namespace GlobalResolutions.Raw

open GlobalResolutions.Prism

/-- The p + 1 consecutive decompositions, indexed by the length of the front block. -/
theorem splits_eq_sum {V : Type*} [AddCommMonoid V] {p : ℕ}
    (F : ∀ r s : ℕ, r + s = p → V) :
    splits p F = ∑ r : Fin (p + 1), F r.val (p - r.val) (by omega) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [splits_succ_left, Fin.sum_univ_succ, ih]
    simp

variable {X : SSet} {R : Type*} [Ring R]

/-- Componentwise formula for (7.1) with the degree of the front cochain specified. -/
def signedProduct (m : ℤ) (a b : Cochain X R) : Cochain X R :=
  ⟨fun n x => splits n fun p q h =>
    Prism.cochainProduct (m - p) AddMonoidHom.mul (a.val p) (b.val q) h x⟩

theorem signedProduct_eq_mul [Coeff R] {m : ℤ} {a : Cochain X R}
    (ha : a ∈ grade X R m) (b : Cochain X R) :
    signedProduct m a b = a * b := by
  ext n σ
  exact (Cochain.mul_val_homogeneous ha b n σ).symm

/-- The identity on every edge, including nondegenerate ones. -/
def edge : Cochain X R :=
  ⟨fun n _ => if n = 1 then 1 else 0⟩

/-- Alternating sum of all faces, in a fixed frame. -/
def full (a : Cochain X R) : Cochain X R :=
  ⟨fun n => match n with
    | 0 => 0
    | p + 1 => fun x => ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • a.val p (X.δ i x)⟩

/-- First and last faces of a component of bidegree `(p, q)`. -/
theorem signs_at_outer_faces {p : ℕ} (q : ℤ) (α : X _⦋p⦌ → R)
    (x : X _⦋p + 1⦌) :
    (∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • α (X.δ i x)) =
      innerCochain α x +
        cochainProduct 0 AddMonoidHom.mul (fun _ : X _⦋1⦌ => 1) α (by omega) x -
        koszul (p + q) • cochainProduct q AddMonoidHom.mul α (fun _ : X _⦋1⦌ => 1) rfl x := by
  have hf : slice 1 p (by omega) x = X.δ 0 x := by
    rw [← slice_after_face (k := 0) (m := p) (by omega) 0 (by simp) x, slice_full]
  have hl : slice 0 p (by omega) x = X.δ (Fin.last (p + 1)) x := by
    rw [← slice_before_face (k := 0) (m := p) (by omega) (Fin.last (p + 1)) (by simp) x, slice_full]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero]
  simp only [cochainProduct, AddMonoidHom.mul_apply, hf, hl, Fin.val_zero, pow_zero,
    Fin.val_last, Fin.val_castSucc, Fin.val_succ, one_smul, one_mul, mul_one,
    Nat.cast_one, zero_mul, koszul_zero, smul_smul, koszul_add, mul_assoc, koszul_sq, koszul_natCast]
  simp only [Fin.succ_castSucc, innerCochain, Prism.inner, pow_succ, mul_neg_one, neg_zsmul]
  abel

theorem edge_identity (x : X _⦋2⦌) :
    let e : X _⦋1⦌ → R := fun _ => 1
    innerCochain e x + cochainProduct 0 AddMonoidHom.mul e e rfl x = 0 := by
  simp [innerCochain, Prism.inner, cochainProduct]

variable [Coeff R] {m : ℤ} {a : Cochain X R}

theorem edge_mem : (edge : Cochain X R) ∈ grade X R 1 := by
  intro p x
  by_cases h : p = 1
  · subst p
    simpa [edge] using (Coeff.one_mem (R := R))
  · simp [edge, h]

theorem edge_mul (a : Cochain X R) (p : ℕ) (x : X _⦋p + 1⦌) :
    (edge * a).val (p + 1) x =
      cochainProduct 0 AddMonoidHom.mul (fun _ : X _⦋1⦌ => 1) (a.val p) (by omega) x := by
  rw [Cochain.mul_val, splits_succ_left]
  cases p <;> simp [edge, splits_succ_left, cochainProduct]

theorem mul_edge (ha : a ∈ grade X R m) (p : ℕ) (x : X _⦋p + 1⦌) :
    (a * edge).val (p + 1) x =
      cochainProduct (m - p) AddMonoidHom.mul (a.val p) (fun _ : X _⦋1⦌ => 1) rfl x := by
  rw [Cochain.mul_val_homogeneous ha, splits_succ_right]
  cases p <;> simp [edge, splits_succ_right, cochainProduct]

/-- The two additional cuts recover the outer faces in every total degree. -/
theorem full_eq (ha : a ∈ grade X R m) :
    full a = differential a + edge * a - koszul m • (a * edge) := by
  ext n x
  cases n with
  | zero => simp [full, Cochain.mul_val, edge]
  | succ p =>
    rw [Cochain.sub_val, Cochain.add_val, Cochain.smul_val, differential_succ,
      edge_mul, mul_edge ha]
    have h := signs_at_outer_faces (m - p) (a.val p) x
    rw [show (p : ℤ) + (m - p) = m by omega] at h
    exact h

theorem edge_flat :
    differential (edge : Cochain X R) + edge * edge = 0 := by
  ext n x
  cases n with
  | zero => simp [Cochain.mul_val, edge]
  | succ p =>
    rw [Cochain.add_val, differential_succ, edge_mul]
    by_cases h : p = 1
    · subst p
      exact edge_identity x
    · simp [edge, h, cochainProduct, innerCochain, Prism.inner]

/-- Adding the identity edge converts full curvature to inner curvature. -/
theorem add_edge_curvature (ha : a ∈ grade X R 1) :
    differential (edge + a) + (edge + a) * (edge + a) = full a + a * a := by
  rw [map_add, full_eq ha, add_mul, mul_add, mul_add,
    eq_neg_of_add_eq_zero_left (edge_flat (X := X) (R := R)), koszul_one, neg_zsmul, one_smul]
  abel

theorem add_edge_mc_iff (ha : a ∈ grade X R 1) :
    differential (edge + a) + (edge + a) * (edge + a) = 0 ↔
      full a + a * a = 0 := by
  rw [add_edge_curvature ha]

/-- Two distinct twists give the Hom differential with the same edge correction. -/
theorem full_twisted (ha : a ∈ grade X R m) (w v : Cochain X R) :
    full a + w * a - koszul m • (a * v) =
      differential a + (edge + w) * a - koszul m • (a * (edge + v)) := by
  rw [full_eq ha, add_mul, mul_add, smul_add]
  abel

end GlobalResolutions.Raw
