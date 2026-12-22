module

public import GlobalResolutions.Normalized

@[expose] public section

/-!
# Plot conditions on cochains in endpoint frames

Fix a graded coefficient ring. A test specifies the subring of regular
coefficient functions on a parameter set. For example, take smooth
matrix-valued functions on an open set. A plot includes a choice of frame
at each vertex. Cocycles and Hom cochains are tested in the frames at their
two endpoints, with the last vertex as source. We assume closure of the
plots only under simplex operators. The regularity of the product, inner
differential and prism will then follow by finite sums.
-/

open CategoryTheory
open scoped Simplicial

noncomputable section

namespace GlobalResolutions.Raw

universe u v w t

/-- The regular functions of each test are stable under the internal parity. -/
structure Tests (R : Type v) [Ring R] [Coeff R] where
  Index : Type w
  points : Index → Type t
  regular : ∀ i, Subring (points i → R)
  parity : ∀ i (a : points i → R), a ∈ regular i → (fun t => Coeff.sign (a t)) ∈ regular i

/-- The same frame is used at a vertex and its repetitions. -/
structure Plots {R : Type v} [Ring R] [Coeff R] (D : Tests R) (X : SSet.{u}) where
  family : ∀ (i : D.Index) (n : ℕ), (D.points i → X _⦋n⦌) →
    (Fin (n + 1) → D.points i → Rˣ) → Prop
  degree : ∀ {i n x a}, family i n x a → ∀ j t, (a j t : R) ∈ Coeff.grade 0
  restrict : ∀ {i n x a}, family i n x a → ∀ {m} (θ : ⦋m⦌ ⟶ ⦋n⦌),
    family i m (fun t => X.map θ.op (x t)) (fun j => a (θ.toOrderHom j))

variable {R : Type v} [Ring R] [Coeff R] {D : Tests R} {X Y : SSet.{u}}

namespace Tests

theorem twist_mem {i : D.Index} {a : D.points i → R} (h : a ∈ D.regular i) (r : ℕ) :
    (fun t => twist r (a t)) ∈ D.regular i := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    simp only [twist_add, show (twist 1 : R ≃+* R) = Coeff.sign by rw [twist, pow_one]]
    exact D.parity i _ ih

theorem splits_mem {i : D.Index} {n : ℕ}
    (F : D.points i → ∀ p r : ℕ, p + r = n → R)
    (h : ∀ p r e, (fun t => F t p r e) ∈ D.regular i) :
    (fun t => splits n (F t)) ∈ D.regular i := by
  induction n with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    exact (D.regular i).add_mem (h 0 (n + 1) (Nat.zero_add _))
      (ih (fun t p r _ => F t (p + 1) r (by omega)) fun p r _ => h _ _ _)

theorem sum_mem {i : D.Index} {n : ℕ} (F : Fin n → D.points i → R)
    (h : ∀ j, F j ∈ D.regular i) : (fun t => ∑ j, F j t) ∈ D.regular i := by
  simpa only [← Finset.sum_apply] using (D.regular i).sum_mem fun j _ => h j

end Tests

namespace Plots

variable (P : Plots D X)

/-- Change coordinates at the target and source of a single simplex. -/
def coords (a b : Rˣ) : R →+ R :=
  (AddMonoidHom.mulRight (↑b⁻¹ : R)).comp (AddMonoidHom.mulLeft (a : R))

omit [Coeff R] in
theorem coords_apply (a b : Rˣ) (x : R) : coords a b x = ↑a * x * ↑b⁻¹ := rfl

/-- At a cut the two changes of coordinates at the middle vertex cancel. -/
theorem coords_cut (a b c : Rˣ) (ha : (a : R) ∈ Coeff.grade 0) (hb : (b : R) ∈ Coeff.grade 0)
    (x y : R) (r : ℕ) :
    coords a c (twist r x * y) = twist r (coords a b x) * coords b c y := by
  have fa : twist r (a : R) = a := by simp [twist_apply r ha]
  have fb : twist r (b : R) = b := by simp [twist_apply r hb]
  have e : twist r (coords a b x) * (b : R) = a * twist r x := by
    calc
      _ = twist r (coords a b x * ↑b) := by rw [map_mul, fb]
      _ = _ := by rw [coords_apply, mul_assoc, Units.inv_mul, mul_one, map_mul, fa]
  rw [coords_apply a c, coords_apply b c, ← mul_assoc, ← mul_assoc, ← mul_assoc, e]

/-- Membership is tested on every framed family, in all simplicial degrees. -/
def Regular (z : Cochain X R) : Prop :=
  ∀ ⦃i n x a⦄, P.family i n x a →
    (fun t => coords (a 0 t) (a (Fin.last n) t) (z.val n (x t))) ∈ D.regular i

variable {P} {i : D.Index} {n m : ℕ}
    {x : D.points i → X _⦋n⦌} {a : Fin (n + 1) → D.points i → Rˣ} {z y : Cochain X R}

theorem Regular.restrict (hz : P.Regular z) (hx : P.family i n x a)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (j k : Fin (n + 1)) (hj : θ.toOrderHom 0 = j)
    (hk : θ.toOrderHom (Fin.last m) = k) :
    (fun t => coords (a j t) (a k t) (z.val m (X.map θ.op (x t)))) ∈ D.regular i := by
  subst j k
  exact hz (P.restrict hx θ)

open GlobalResolutions.Prism in
theorem Regular.mul (hz : P.Regular z) (hy : P.Regular y) : P.Regular (z * y) := by
  intro i n x a hx
  simp only [Cochain.mul_val, map_splits]
  apply Tests.splits_mem
  intro p r e
  let j : Fin (n + 1) := ⟨p, by omega⟩
  have hf := hz.restrict hx (sliceMap 0 p (by omega)) 0 j
    (by rfl) (by ext; exact Nat.zero_add _)
  have hb := hy.restrict hx (sliceMap p r e.le) j (Fin.last n)
    (by rfl) (by ext; exact e)
  have cut (t : D.points i) := coords_cut (a 0 t) (a j t) (a (Fin.last n) t)
    (P.degree hx 0 t) (P.degree hx j t)
  simp only [cut]
  exact (D.regular i).mul_mem (Tests.twist_mem hf r) hb

/-- This subring includes the twisting elements as well as morphisms. -/
def regular (P : Plots D X) : Subring (Cochain X R) where
  carrier := {z | P.Regular z}
  zero_mem' := by
    intro i n x a _
    simp only [Cochain.zero_val, map_zero]
    exact (D.regular i).zero_mem
  one_mem' := by
    intro i n x a _
    cases n with
    | zero =>
      simp only [Cochain.one_val_zero, coords_apply, mul_one, Fin.last_zero, Units.mul_inv]
      exact (D.regular i).one_mem
    | succ n =>
      simp only [Cochain.one_val_succ, map_zero]
      exact (D.regular i).zero_mem
  add_mem' := by
    intro x y hx hy i n u a hu
    simp only [Cochain.add_val, map_add]
    exact (D.regular i).add_mem (hx hu) (hy hu)
  neg_mem' := by
    intro x hx i n u a hu
    simp only [Cochain.neg_val, map_neg]
    exact (D.regular i).neg_mem (hx hu)
  mul_mem' := Regular.mul

end Plots

end GlobalResolutions.Raw
