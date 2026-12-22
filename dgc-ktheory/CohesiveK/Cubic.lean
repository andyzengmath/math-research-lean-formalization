module

public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The cubic differential graded algebra and its flat connections

Coordinates in `Forms V` are the coefficients of 1, x and x², in that order. The product
is the truncated polynomial product, with no graded commutativity relation. A connection
on V in coefficient degree zero is a linear map on these triples, homogeneous of degree
one and satisfying the signed Leibniz rule. The classification includes arbitrary V.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The underlying vector space of V tensored with the cubic algebra. -/
abbrev Forms (V : Type*) := V × V × V

/-- The homogeneous pieces are the three coordinate axes. -/
def Homogeneous (n : ℕ) (u : Forms V) : Prop :=
  (n ≠ 0 → u.1 = 0) ∧ (n ≠ 1 → u.2.1 = 0) ∧ (n ≠ 2 → u.2.2 = 0)

/-- Multiplication on the right by a truncated polynomial. -/
def act (v : Forms V) (a : Forms k) : Forms V :=
  (a.1 • v.1, a.2.1 • v.1 + a.1 • v.2.1, a.2.2 • v.1 + a.2.1 • v.2.1 + a.1 • v.2.2)

/-- Multiplication in k[x]/(x³). -/
def mul (a b : Forms k) : Forms k := act a b

def unit (k : Type*) [Field k] : Forms k := (1, 0, 0)

def x (k : Type*) [Field k] : Forms k := (0, 1, 0)

/-- Sign of a homogeneous input, extended linearly. -/
def parity (v : Forms V) : Forms V := (v.1, -v.2.1, v.2.2)

theorem act_assoc (v : Forms V) (a b : Forms k) :
    act (act v a) b = act v (mul a b) := by
  ext <;> simp [act, mul] <;> module

@[simp] theorem act_unit (v : Forms V) : act v (unit k) = v := by simp [act, unit]

theorem mul_assoc (a b c : Forms k) : mul (mul a b) c = mul a (mul b c) :=
  act_assoc a b c

@[simp] theorem unit_mul (a : Forms k) : mul (unit k) a = a := by simp [mul, act, unit]

@[simp] theorem mul_unit (a : Forms k) : mul a (unit k) = a := act_unit a

theorem mul_add (a b c : Forms k) : mul a (b + c) = mul a b + mul a c := by
  ext <;> simp [mul, act] <;> ring

theorem add_mul (a b c : Forms k) : mul (a + b) c = mul a c + mul b c := by
  ext <;> simp [mul, act] <;> ring

theorem smul_mul (c : k) (a b : Forms k) : mul (c • a) b = c • mul a b := by
  ext <;> simp [act, mul] <;> ring

theorem mul_smul (c : k) (a b : Forms k) : mul a (c • b) = c • mul a b := by
  ext <;> simp [act, mul] <;> ring

theorem x_sq : mul (x k) (x k) = (0, 0, 1) := by simp [mul, x, act]

theorem x_cube : mul (mul (x k) (x k)) (x k) = 0 := by
  rw [x_sq]
  simp [mul, x, act]

theorem dim : Module.finrank k (Forms k) = 3 := by
  simp [Forms, Module.finrank_prod]

theorem homogeneous_mul {m n : ℕ} {a b : Forms k} (ha : Homogeneous m a)
    (hb : Homogeneous n b) : Homogeneous (m + n) (mul a b) := by
  have vanish {i j : ℕ} {r s : k} (hr : m ≠ i → r = 0) (hs : n ≠ j → s = 0)
      (h : m + n ≠ i + j) : s * r = 0 := by
    by_cases e : m = i
    · rw [hs (by omega), zero_mul]
    · rw [hr e, mul_zero]
  refine ⟨vanish ha.1 hb.1, fun h ↦ ?_, fun h ↦ ?_⟩
  · change b.2.1 * a.1 + b.1 * a.2.1 = 0
    rw [vanish ha.1 hb.2.1 h, vanish ha.2.1 hb.1 h, add_zero]
  · change b.2.2 * a.1 + b.2.1 * a.2.1 + b.1 * a.2.2 = 0
    rw [vanish ha.1 hb.2.2 h, vanish ha.2.1 hb.2.1 h, vanish ha.2.2 hb.1 h, add_zero, add_zero]

theorem parity_eq {n : ℕ} {v : Forms k} (hv : Homogeneous n v) :
    parity v = (-1 : k) ^ n • v := by
  rcases n with _ | _ | _ | n
  · ext <;> simp [parity, hv.2.1 (by decide)]
  · ext <;> simp [parity, hv.1 (by decide), hv.2.2 (by decide)]
  · ext <;> simp [parity, hv.2.1 (by decide)]
  · ext <;> simp [parity, hv.1 (by omega), hv.2.1 (by omega), hv.2.2 (by omega)]

/-- The differential vanishes on 1 and x² and sends x to −x². -/
def d : Module.End k (Forms k) where
  toFun a := (0, 0, -a.2.1)
  map_add' a b := by simp [add_comm]
  map_smul' c a := by simp

theorem dx : d (x k) = -mul (x k) (x k) := by simp [x, d, mul, act]

theorem d_sq (a : Forms k) : d (d a) = 0 := by simp [d]

theorem leibniz (a b : Forms k) :
    d (mul a b) = mul (d a) b + mul (parity a) (d b) := by
  ext <;> simp [d, act, mul, parity]

theorem aug_mul (a b : Forms k) : (mul a b).1 = a.1 * b.1 := mul_comm _ _

/-- A contracting homotopy on the augmentation ideal, extended by zero on constants. -/
def contract : Module.End k (Forms k) where
  toFun a := (0, -a.2.2, 0)
  map_add' a b := by simp [add_comm]
  map_smul' c a := by simp

theorem contraction (a : Forms k) :
    d (contract a) + contract (d a) = a - a.1 • unit k := by
  ext <;> simp [contract, d, unit]

/-- A degree-one operator on V ⊗ A satisfying Block's rule for a right module. -/
def IsConnection (D : Module.End k (Forms V)) : Prop :=
  (∀ n v, Homogeneous n v → Homogeneous (n + 1) (D v)) ∧
    ∀ v (a : Forms k), D (act v a) = act (D v) a + act (parity v) (d a)

/-- The extension of v ↦ X(v)x. -/
def connection (X : Module.End k V) : Module.End k (Forms V) where
  toFun v := (0, X v.1, X v.2.1 - v.2.1)
  map_add' v w := by simp [add_sub_add_comm]
  map_smul' c v := by simp [smul_sub]

theorem isConnection (X : Module.End k V) : IsConnection (connection X) := by
  constructor
  · intro n v h
    refine ⟨fun _ ↦ rfl, fun hn ↦ ?_, fun hn ↦ ?_⟩
    · simp [connection, h.1 (by omega)]
    · simp [connection, h.2.1 (by omega)]
  · intro v a
    ext <;> simp [act, connection, parity, d]
    module

/-- Every connection is uniquely determined by its value on coefficient vectors. -/
theorem classify (D : Module.End k (Forms V)) :
    IsConnection D ↔ ∃! X : Module.End k V, D = connection X := by
  constructor
  · rintro ⟨degree, rule⟩
    let X := (LinearMap.fst k V V).comp ((LinearMap.snd k V (V × V)).comp
      (D.comp (LinearMap.inl k V (V × V))))
    have base (v : V) : D (v, 0, 0) = (0, X v, 0) := by
      have h := degree 0 (v, 0, 0) (by simp [Homogeneous])
      exact Prod.ext (h.1 (by decide)) (Prod.ext rfl (h.2.2 (by decide)))
    refine ⟨X, ?_, ?_⟩
    · have onX (v : V) : D (0, v, 0) = (0, 0, X v - v) := by
        simpa [act, x, parity, d, base, sub_eq_add_neg] using rule (v, 0, 0) (x k)
      have onSq (v : V) : D (0, 0, v) = (0, 0, 0) := by
        simpa [act, parity, d, base] using rule (v, 0, 0) (0, 0, 1)
      apply LinearMap.ext
      rintro ⟨u, v, w⟩
      have split : (u, v, w) = (u, 0, 0) + (0, v, 0) + (0, 0, w) := by simp
      rw [split, map_add, map_add, base, onX, onSq, ← split]
      simp [connection]
    · intro Y hY
      apply LinearMap.ext
      intro v
      have h := base v
      rw [hY] at h
      exact congrArg (fun z ↦ z.2.1) h
  · rintro ⟨X, rfl, _⟩
    exact isConnection X

/-- Flatness is exactly the single relation X² = X. -/
theorem flat_iff (X : Module.End k V) :
    connection X * connection X = 0 ↔ IsIdempotentElem X := by
  rw [isIdempotentElem_iff]
  constructor
  · intro h
    apply LinearMap.ext
    intro v
    exact sub_eq_zero.mp (congrArg (fun z ↦ z.2.2) (DFunLike.congr_fun h (v, 0, 0)))
  · intro h
    apply LinearMap.ext
    intro v
    have he : X (X v.1) = X v.1 := DFunLike.congr_fun h _
    simp [connection, he]

theorem zero_connection : connection (0 : Module.End k k) = d := by
  ext <;> simp [connection, d]

theorem homogeneous_d {n : ℕ} {a : Forms k} (h : Homogeneous n a) :
    Homogeneous (n + 1) (d a) := by
  rw [← zero_connection]
  exact (isConnection 0).1 n a h

/-- Over a fixed coefficient space every flat connection, with its full extension, is
represented by a unique idempotent. -/
def flatEquiv (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    {X : Module.End k V // IsIdempotentElem X} ≃
      {D : Module.End k (Forms V) // IsConnection D ∧ D * D = 0} :=
  Equiv.ofBijective
    (fun X ↦ ⟨connection X.val, isConnection X.val, (flat_iff X.val).mpr X.property⟩) <| by
      constructor
      · intro X Y h
        apply Subtype.ext
        apply LinearMap.ext
        intro v
        exact congrArg (fun z ↦ z.2.1) (DFunLike.congr_fun (congrArg Subtype.val h) (v, 0, 0))
      · rintro ⟨D, hD, hd⟩
        obtain ⟨X, rfl, _⟩ := (classify D).mp hD
        exact ⟨⟨X, (flat_iff X).mp hd⟩, rfl⟩

variable {W : Type*} [AddCommGroup W] [Module k W]

/-- Scalar extension of a coefficient map. -/
def extend (f : V →ₗ[k] W) (v : Forms V) : Forms W := (f v.1, f v.2.1, f v.2.2)

/-- The horizontal maps are exactly the intertwiners of the two operators. -/
theorem horizontal_iff (X : Module.End k V) (Y : Module.End k W) (f : V →ₗ[k] W) :
    (∀ v, connection Y (extend f v) = extend f (connection X v)) ↔ ∀ v, Y (f v) = f (X v) := by
  constructor
  · exact fun h v ↦ congrArg (fun w ↦ w.2.1) (h (v, 0, 0))
  · intro h v
    simp [extend, connection, h]

end CohesiveK.Cubic
