module

public import HomDescent.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import Mathlib.Tactic.Abel

/-!
# The signed curved double

Section 6 uses the parity action on a shifted copy of the complement.
The connections are continuous complex-linear operators on total spaces.
The curvature acts on the left, and its commutator enters the computation
of the square of a connection on a product.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Curved

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]

/-- Graded coefficient data. Parity denotes the sign action on the total algebra. -/
structure Coefficients (A : Type*) [Ring A] [Algebra ℂ A] [TopologicalSpace A] where
  grade : ℤ → Submodule ℂ A
  spans : (⨆ i, grade i) = ⊤
  one_grade : (1 : A) ∈ grade 0
  mul_grade : ∀ {i j} {a b}, a ∈ grade i → b ∈ grade j → a * b ∈ grade (i + j)
  parity : A →ₐ[ℂ] A
  continuous_parity : Continuous parity
  sign : ∀ i a, a ∈ grade i → parity a = (-1 : ℂ) ^ i • a
  c : A
  c_grade : c ∈ grade 2
  d : A →L[ℂ] A
  d_grade : ∀ i a, a ∈ grade i → d a ∈ grade (i + 1)
  leibniz : ∀ a b, d (a * b) = d a * b + parity a * d b
  square : ∀ a, d (d a) = c * a - a * c
  bianchi : d c = 0

namespace Coefficients

variable (D : Coefficients A)

theorem parity_mem {i a} (ha : a ∈ D.grade i) : D.parity a ∈ D.grade i := by
  rw [D.sign i a ha]
  exact (D.grade i).smul_mem _ ha

theorem parity_c : D.parity D.c = D.c := by
  rw [D.sign 2 D.c D.c_grade]
  simp

theorem parity_sq (a : A) : D.parity (D.parity a) = a := by
  have ha : a ∈ ⨆ i, D.grade i := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade (motive := fun x ↦ D.parity (D.parity x) = x)
    ha ?_ ?_ ?_
  · intro i x hx
    rw [D.sign i x hx, map_smul, D.sign i x hx, smul_smul, ← mul_zpow]
    simp
  · simp
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

theorem parity_mem_iff {i a} : D.parity a ∈ D.grade i ↔ a ∈ D.grade i :=
  ⟨fun h ↦ by simpa only [D.parity_sq] using D.parity_mem h, D.parity_mem⟩

def parityEquiv : A ≃L[ℂ] A where
  toFun := D.parity
  invFun := D.parity
  left_inv := D.parity_sq
  right_inv := D.parity_sq
  map_add' := map_add D.parity
  map_smul' := map_smul D.parity
  continuous_toFun := D.continuous_parity
  continuous_invFun := D.continuous_parity

theorem d_parity (a : A) : D.d (D.parity a) = -D.parity (D.d a) := by
  have ha : a ∈ ⨆ i, D.grade i := by rw [D.spans]; exact Submodule.mem_top
  refine Submodule.iSup_induction D.grade
    (motive := fun x ↦ D.d (D.parity x) = -D.parity (D.d x)) ha ?_ ?_ ?_
  · intro i x hx
    rw [D.sign i x hx, map_smul, D.sign _ _ (D.d_grade i x hx),
      zpow_add₀ (show (-1 : ℂ) ≠ 0 by simp), zpow_one, mul_neg_one, neg_smul, neg_neg]
  · simp
  · intro x y hx hy
    simp only [map_add, hx, hy]
    abel

end Coefficients

variable {D : Coefficients A}
  {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]

/-- A graded left action by continuous linear operators. -/
structure Representation (D : Coefficients A) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M] where
  grade : ℤ → Submodule ℂ M
  act : A →ₐ[ℂ] (M →L[ℂ] M)
  act_grade : ∀ {i j a x}, a ∈ D.grade i → x ∈ grade j → act a x ∈ grade (i + j)

namespace Representation

variable (X : Representation D M) (Y : Representation D N)

def prod : Representation D (M × N) where
  grade i := (X.grade i).prod (Y.grade i)
  act :=
    { toFun := fun a ↦ (X.act a).prodMap (Y.act a)
      map_zero' := by simp only [map_zero]; rfl
      map_one' := by simp only [map_one]; rfl
      map_add' := by intros; simp only [map_add]; rfl
      map_mul' := by intros; simp only [map_mul]; rfl
      commutes' := by intros; simp only [AlgHom.commutes]; rfl }
  act_grade ha hx := ⟨X.act_grade ha hx.1, Y.act_grade ha hx.2⟩

/-- The signed shift has degree-`i` part equal to the old degree-`i - 1` part. -/
def shift : Representation D M where
  grade i := X.grade (i - 1)
  act := X.act.comp D.parity
  act_grade := by
    intro i j a x ha hx
    rw [add_sub_assoc]
    exact X.act_grade (D.parity_mem ha) hx

theorem shift_act {i a} (ha : a ∈ D.grade i) (x : M) :
    X.shift.act a x = (-1 : ℂ) ^ i • X.act a x := by
  change X.act (D.parity a) x = _
  rw [D.sign i a ha, map_smul, smul_apply]

end Representation

/-- Connections include the projected connection on the complement, whose
square can differ from the curvature action. -/
structure Connection (D : Coefficients A) (M : Type*) [AddCommGroup M] [Module ℂ M]
    [TopologicalSpace M] [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
    extends Representation D M where
  d : M →L[ℂ] M
  d_grade : ∀ i x, x ∈ grade i → d x ∈ grade (i + 1)
  leibniz : ∀ a x, d (act a x) = act (D.d a) x + act (D.parity a) (d x)

namespace Connection

variable (X : Connection D M) (Y : Connection D N)

def IsCurved : Prop := ∀ x, X.d (X.d x) = X.act D.c x

def prod : Connection D (M × N) where
  toRepresentation := X.toRepresentation.prod Y.toRepresentation
  d := X.d.prodMap Y.d
  d_grade i x hx := ⟨X.d_grade i x.1 hx.1, Y.d_grade i x.2 hx.2⟩
  leibniz a x := Prod.ext (X.leibniz a x.1) (Y.leibniz a x.2)

theorem prod_curved (hx : X.IsCurved) (hy : Y.IsCurved) : (X.prod Y).IsCurved :=
  fun x ↦ Prod.ext (hx x.1) (hy x.2)

def shift : Connection D M where
  toRepresentation := X.toRepresentation.shift
  d := -X.d
  d_grade := by
    intro i x hx
    change -X.d x ∈ X.grade (i + 1 - 1)
    rw [show i + 1 - 1 = i - 1 + 1 by omega]
    exact (X.grade _).neg_mem (X.d_grade _ x hx)
  leibniz := by
    intro a x
    change -X.d (X.act (D.parity a) x) =
      X.act (D.parity (D.d a)) x + X.act (D.parity (D.parity a)) (-X.d x)
    rw [X.leibniz, D.d_parity, map_neg, neg_apply, map_neg]
    abel

theorem shift_curved (hx : X.IsCurved) : X.shift.IsCurved := by
  intro x
  change -X.d (-X.d x) = X.act (D.parity D.c) x
  rw [map_neg, neg_neg, hx x, D.parity_c]

/-- The two mixed terms cancel and leave the full curvature commutator. -/
theorem square_act (a : A) (x : M) :
    X.d (X.d (X.act a x)) = X.act (D.c * a - a * D.c) x + X.act a (X.d (X.d x)) := by
  rw [X.leibniz, map_add, X.leibniz, X.leibniz, D.square, D.d_parity,
    D.parity_sq, map_neg, neg_apply]
  abel

def theta : M →L[ℂ] M := X.act D.c - X.d.comp X.d

theorem theta_apply (x : M) : X.theta x = X.act D.c x - X.d (X.d x) := rfl

theorem theta_grade {i x} (hx : x ∈ X.grade i) : X.theta x ∈ X.grade (i + 2) := by
  rw [X.theta_apply]
  apply Submodule.sub_mem
  · rw [add_comm]
    exact X.act_grade D.c_grade hx
  · rw [show i + 2 = i + 1 + 1 by omega]
    exact X.d_grade _ _ (X.d_grade i x hx)

theorem theta_act (a : A) (x : M) : X.theta (X.act a x) = X.act a (X.theta x) := by
  rw [X.theta_apply, X.square_act, map_sub, map_mul, map_mul, sub_apply, X.theta_apply, map_sub]
  simp only [mul_apply_eq_comp]
  abel

theorem d_theta (x : M) : X.d (X.theta x) = X.theta (X.d x) := by
  rw [X.theta_apply, X.theta_apply, map_sub, X.leibniz, D.bianchi, map_zero, zero_apply,
    zero_add, D.parity_c]

/-- The connection matrix on the complement and its signed shift. -/
def doubleD : M × M →L[ℂ] M × M :=
  let fst := ContinuousLinearMap.fst ℂ M M
  let snd := ContinuousLinearMap.snd ℂ M M
  (X.d.comp fst + X.theta.comp snd).prod (fst - X.d.comp snd)

theorem doubleD_apply (z : M × M) :
    X.doubleD z = (X.d z.1 + X.theta z.2, z.1 - X.d z.2) := rfl

def double : Connection D (M × M) where
  toRepresentation := X.toRepresentation.prod X.toRepresentation.shift
  d := X.doubleD
  d_grade := by
    intro i z hz
    have hy : z.2 ∈ X.grade (i - 1) := hz.2
    change X.d z.1 + X.theta z.2 ∈ X.grade (i + 1) ∧ z.1 - X.d z.2 ∈ X.grade (i + 1 - 1)
    constructor
    · apply (X.grade (i + 1)).add_mem (X.d_grade i z.1 hz.1)
      rw [show i + 1 = i - 1 + 2 by omega]
      exact X.theta_grade hy
    · rw [add_sub_cancel_right]
      apply (X.grade i).sub_mem hz.1
      simpa only [sub_add_cancel] using X.d_grade _ _ hy
  leibniz := by
    intro a z
    apply Prod.ext
    · change X.d (X.act a z.1) + X.theta (X.act (D.parity a) z.2) =
        X.act (D.d a) z.1 + X.act (D.parity a) (X.d z.1 + X.theta z.2)
      rw [X.leibniz, X.theta_act, map_add, add_assoc]
    · change X.act a z.1 - X.d (X.act (D.parity a) z.2) =
        X.act (D.parity (D.d a)) z.2 + X.act (D.parity (D.parity a)) (z.1 - X.d z.2)
      rw [X.leibniz, D.d_parity, map_neg, neg_apply, D.parity_sq, map_sub]
      abel

theorem double_curved : X.double.IsCurved := by
  intro z
  change X.doubleD (X.doubleD z) = (X.act D.c z.1, X.act (D.parity D.c) z.2)
  rw [D.parity_c]
  apply Prod.ext
  · change X.d (X.d z.1 + X.theta z.2) + X.theta (z.1 - X.d z.2) = X.act D.c z.1
    rw [map_add, map_sub, X.d_theta, X.theta_apply z.1]
    abel
  · change X.d z.1 + X.theta z.2 - X.d (z.1 - X.d z.2) = X.act D.c z.2
    rw [map_sub, X.theta_apply]
    abel

/-- The contraction sends `(x,y)` to `(y,0)`. -/
def contraction : M × M →L[ℂ] M × M := (ContinuousLinearMap.snd ℂ M M).prod 0

theorem contraction_grade {i z} (hz : z ∈ X.double.grade i) :
    contraction z ∈ X.double.grade (i - 1) :=
  ⟨hz.2, Submodule.zero_mem _⟩

theorem contraction_act (a : A) (z : M × M) :
    contraction (X.double.act a z) = X.double.act (D.parity a) (contraction z) := by
  change (X.act (D.parity a) z.2, (0 : M)) =
    (X.act (D.parity a) z.2, X.act (D.parity (D.parity a)) 0)
  rw [map_zero]

theorem contract (z : M × M) :
    X.double.d (contraction z) + contraction (X.double.d z) = z := by
  apply Prod.ext
  · change X.d z.2 + X.theta 0 + (z.1 - X.d z.2) = z.1
    rw [map_zero]
    abel
  · change z.2 - X.d 0 + 0 = z.2
    rw [map_zero, sub_zero, add_zero]

/-- Compatibility with a projection that intertwines the connections and
the two curvature actions, including projections to a different algebra. -/
theorem double_natural {B : Type*} [Ring B] [Algebra ℂ B] [TopologicalSpace B]
    {D' : Coefficients B} (Z : Connection D' N) (f : M →L[ℂ] N)
    (hd : ∀ x, Z.d (f x) = f (X.d x))
    (hc : ∀ x, Z.act D'.c (f x) = f (X.act D.c x)) (z : M × M) :
    Z.double.d (f.prodMap f z) = f.prodMap f (X.double.d z) := by
  change (Z.d (f z.1) + Z.theta (f z.2), f z.1 - Z.d (f z.2)) =
    (f (X.d z.1 + X.theta z.2), f (z.1 - X.d z.2))
  rw [Z.theta_apply, X.theta_apply, hc, hd, hd, hd, map_add, map_sub, map_sub]

end Connection

/-- The defining continuous graded presentation, including its inverse. -/
structure GradedIso (X : Representation D M) (Y : Representation D N) where
  e : M ≃L[ℂ] N
  grade : ∀ i x, x ∈ X.grade i ↔ e x ∈ Y.grade i
  act : ∀ a x, e (X.act a x) = Y.act a (e x)

namespace GradedIso

variable {X : Representation D M} {Y : Representation D N} (s : GradedIso X Y)

theorem symm_grade (i : ℤ) (y : N) : s.e.symm y ∈ X.grade i ↔ y ∈ Y.grade i := by
  rw [s.grade, s.e.apply_symm_apply]

theorem symm_act (a : A) (y : N) : s.e.symm (Y.act a y) = X.act a (s.e.symm y) := by
  apply s.e.injective
  rw [s.e.apply_symm_apply, s.act, s.e.apply_symm_apply]

end GradedIso

/-- The inclusion and projection commute with the connections strictly. -/
structure ClosedRetract (R : Connection D M) (Z : Connection D N) where
  incl : M →L[ℂ] N
  retr : N →L[ℂ] M
  incl_grade : ∀ i x, x ∈ R.grade i → incl x ∈ Z.grade i
  retr_grade : ∀ i z, z ∈ Z.grade i → retr z ∈ R.grade i
  incl_act : ∀ a x, incl (R.act a x) = Z.act a (incl x)
  retr_act : ∀ a z, retr (Z.act a z) = R.act a (retr z)
  incl_chain : ∀ x, Z.d (incl x) = incl (R.d x)
  retr_chain : ∀ z, R.d (retr z) = retr (Z.d z)
  split : ∀ x, retr (incl x) = x

variable {Q : Type*} [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q]
  [IsTopologicalAddGroup Q] [ContinuousConstSMul ℂ Q]

namespace Connection

variable (R : Connection D M)

/-- Project the free connection to the graded complement of the summand. -/
def projectComplement (L : Representation D N) (F : Connection D Q)
    (s : GradedIso (R.toRepresentation.prod L) F.toRepresentation) : Connection D N where
  toRepresentation := L
  d := (ContinuousLinearMap.snd ℂ M N).comp (s.e.symm.toContinuousLinearMap.comp
    (F.d.comp (s.e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ M N))))
  d_grade := by
    intro i x hx
    have hi := (s.grade i (0, x)).mp ⟨(R.grade i).zero_mem, hx⟩
    exact ((s.symm_grade (i + 1) _).mpr (F.d_grade i _ hi)).2
  leibniz := by
    intro a x
    have hi : s.e (0, L.act a x) = F.act a (s.e (0, x)) := by
      have h := s.act a (0, x)
      change s.e (R.act a 0, L.act a x) = _ at h
      simpa only [map_zero] using h
    change (s.e.symm (F.d (s.e (0, L.act a x)))).2 =
      L.act (D.d a) x + L.act (D.parity a) (s.e.symm (F.d (s.e (0, x)))).2
    rw [hi, F.leibniz, map_add, s.symm_act, s.symm_act, s.e.symm_apply_apply]
    rfl

variable (L : Connection D N)

/-- The enlarged module is the sum of the original, its shift, and the curved double. -/
def enlarge : Connection D ((M × M) × N × N) := (R.prod R.shift).prod L.double

theorem enlarge_curved (h : R.IsCurved) : (R.enlarge L).IsCurved :=
  (R.prod R.shift).prod_curved L.double (R.prod_curved R.shift h (R.shift_curved h))
    L.double_curved

def closedRetract : ClosedRetract R (R.enlarge L) where
  incl := (ContinuousLinearMap.inl ℂ (M × M) (N × N)).comp (ContinuousLinearMap.inl ℂ M M)
  retr := (ContinuousLinearMap.fst ℂ M M).comp (ContinuousLinearMap.fst ℂ (M × M) (N × N))
  incl_grade i x hx := ⟨⟨hx, (R.shift.grade i).zero_mem⟩, (L.double.grade i).zero_mem⟩
  retr_grade _ _ hz := hz.1.1
  incl_act a x := by
    change ((R.act a x, (0 : M)), (0 : N × N)) = ((R.act a x, R.shift.act a 0), L.double.act a 0)
    rw [map_zero, map_zero]
  retr_act _ _ := rfl
  incl_chain x := by
    change ((R.d x, R.shift.d 0), L.double.d 0) = ((R.d x, (0 : M)), (0 : N × N))
    rw [map_zero, map_zero]
  retr_chain _ := rfl
  split _ := rfl

/-- Reorder the four pieces as the given presentation and its signed shift. -/
def enlargeIso {F : Representation D Q}
    (s : GradedIso (R.toRepresentation.prod L.toRepresentation) F) :
    GradedIso (R.enlarge L).toRepresentation (F.prod F.shift) where
  e := (ContinuousLinearEquiv.prodProdProdComm ℂ M M N N).trans (s.e.prodCongr s.e)
  grade := by
    intro i z
    change ((z.1.1 ∈ R.grade i ∧ z.1.2 ∈ R.grade (i - 1)) ∧
        (z.2.1 ∈ L.grade i ∧ z.2.2 ∈ L.grade (i - 1))) ↔
      (s.e (z.1.1, z.2.1) ∈ F.grade i ∧ s.e (z.1.2, z.2.2) ∈ F.grade (i - 1))
    rw [← s.grade, ← s.grade]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
      fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩
  act a z := Prod.ext (s.act a (z.1.1, z.2.1)) (s.act (D.parity a) (z.1.2, z.2.2))

end Connection

/-- A continuous graded-free presentation on a finite family of generators.
Each coefficient is indexed by the degree of its own generator. -/
structure FiniteFree (X : Representation D M) (ι : Type*) [Finite ι] where
  degree : ι → ℤ
  assemble : (ι → A) ≃L[ℂ] M
  grade : ∀ n v, assemble v ∈ X.grade n ↔ ∀ i, v i ∈ D.grade (n - degree i)
  act : ∀ a v, assemble (fun i ↦ a * v i) = X.act a (assemble v)

namespace FiniteFree

variable {X : Representation D M} {Y : Representation D N}
  {ι κ : Type*} [Finite ι] [Finite κ] (b : FiniteFree X ι)

/-- On the shifted generators the coefficients act through the parity sign. -/
def shift : FiniteFree X.shift ι where
  degree i := b.degree i + 1
  assemble := (ContinuousLinearEquiv.piCongrRight (fun _ : ι ↦ D.parityEquiv)).trans b.assemble
  grade := by
    intro n v
    change b.assemble (fun i ↦ D.parity (v i)) ∈ X.grade (n - 1) ↔
      ∀ i, v i ∈ D.grade (n - (b.degree i + 1))
    rw [b.grade]
    apply forall_congr'
    intro i
    rw [D.parity_mem_iff, show n - 1 - b.degree i = n - (b.degree i + 1) by omega]
  act := by
    intro a v
    change b.assemble (fun i ↦ D.parity (a * v i)) =
      X.act (D.parity a) (b.assemble (fun i ↦ D.parity (v i)))
    simpa only [map_mul] using b.act (D.parity a) (fun i ↦ D.parity (v i))

def prod (c : FiniteFree Y κ) : FiniteFree (X.prod Y) (ι ⊕ κ) where
  degree := Sum.elim b.degree c.degree
  assemble := (ContinuousLinearEquiv.sumPiEquivProdPi ℂ ι κ (fun _ ↦ A)).trans
    (b.assemble.prodCongr c.assemble)
  grade := by
    intro n v
    change (b.assemble (fun i ↦ v (.inl i)) ∈ X.grade n ∧
        c.assemble (fun i ↦ v (.inr i)) ∈ Y.grade n) ↔
      ∀ i, v i ∈ D.grade (n - Sum.elim b.degree c.degree i)
    rw [b.grade, c.grade]
    constructor
    · intro h i
      cases i with
      | inl i => exact h.1 i
      | inr i => exact h.2 i
    · exact fun h ↦ ⟨fun i ↦ h (.inl i), fun i ↦ h (.inr i)⟩
  act a v := Prod.ext (b.act a (fun i ↦ v (.inl i))) (c.act a (fun i ↦ v (.inr i)))

def pullback (s : GradedIso Y X) : FiniteFree Y ι where
  degree := b.degree
  assemble := b.assemble.trans s.e.symm
  grade n v := (s.symm_grade n (b.assemble v)).trans (b.grade n v)
  act a v := by
    change s.e.symm (b.assemble (fun i ↦ a * v i)) = Y.act a (s.e.symm (b.assemble v))
    rw [b.act, s.symm_act]

/-- The free connection applies the coefficient differential to each coordinate. -/
def connection : Connection D M := by
  let coeff : (ι → A) →L[ℂ] (ι → A) :=
    ContinuousLinearMap.pi fun i : ι ↦ D.d.comp (ContinuousLinearMap.proj i)
  let d := b.assemble.toContinuousLinearMap.comp (coeff.comp b.assemble.symm.toContinuousLinearMap)
  have hd (v) : d (b.assemble v) = b.assemble (fun i ↦ D.d (v i)) := by
    change b.assemble (fun i ↦ D.d (b.assemble.symm (b.assemble v) i)) = _
    rw [b.assemble.symm_apply_apply]
  refine { toRepresentation := X, d := d, d_grade := ?_, leibniz := ?_ }
  · intro n x hx
    obtain ⟨v, rfl⟩ := b.assemble.surjective x
    rw [hd, b.grade]
    intro i
    rw [show n + 1 - b.degree i = n - b.degree i + 1 by omega]
    exact D.d_grade _ _ ((b.grade n v).mp hx i)
  · intro a x
    obtain ⟨v, rfl⟩ := b.assemble.surjective x
    rw [← b.act, hd, hd, ← b.act, ← b.act, ← map_add]
    apply congrArg b.assemble
    funext i
    exact D.leibniz a (v i)

end FiniteFree

variable {ι : Type*} [Finite ι]

theorem Connection.difference_grade (R : Connection D M) (b : FiniteFree R.toRepresentation ι)
    {i x} (hx : x ∈ R.grade i) : (R.d - b.connection.d) x ∈ R.grade (i + 1) :=
  (R.grade _).sub_mem (R.d_grade i x hx) (b.connection.d_grade i x hx)

/-- A connection in the free presentation differs from its coefficient
connection by a graded-linear map of degree one. -/
theorem Connection.difference_act (R : Connection D M) (b : FiniteFree R.toRepresentation ι)
    (a : A) (x : M) :
    (R.d - b.connection.d) (R.act a x) = R.act (D.parity a) ((R.d - b.connection.d) x) := by
  have h : b.connection.d (R.act a x) =
      R.act (D.d a) x + R.act (D.parity a) (b.connection.d x) := b.connection.leibniz a x
  rw [sub_apply, sub_apply, R.leibniz, h, map_sub]
  abel

/-- Lemma 6.1 from a chosen continuous graded splitting of the free module. -/
theorem finiteFree_enlargement (R : Connection D M) (curved : R.IsCurved)
    (L : Representation D N) {F : Representation D Q} (b : FiniteFree F ι)
    (s : GradedIso (R.toRepresentation.prod L) F) :
    ∃ Z : Connection D ((M × M) × N × N), Z.IsCurved ∧
      Nonempty (ClosedRetract R Z) ∧ Nonempty (FiniteFree Z.toRepresentation (ι ⊕ ι)) := by
  let Y := R.projectComplement L b.connection s
  exact ⟨R.enlarge Y, R.enlarge_curved Y curved, ⟨R.closedRetract Y⟩,
    ⟨(b.prod b.shift).pullback (R.enlargeIso Y s)⟩⟩

namespace Connection

variable {B : Type*} [Ring B] [Algebra ℂ B] [TopologicalSpace B] {D' : Coefficients B}
  {M' N' Q' : Type*}
  [AddCommGroup M'] [Module ℂ M'] [TopologicalSpace M']
  [IsTopologicalAddGroup M'] [ContinuousConstSMul ℂ M']
  [AddCommGroup N'] [Module ℂ N'] [TopologicalSpace N']
  [IsTopologicalAddGroup N'] [ContinuousConstSMul ℂ N']
  [AddCommGroup Q'] [Module ℂ Q'] [TopologicalSpace Q']
  [IsTopologicalAddGroup Q'] [ContinuousConstSMul ℂ Q']
  (R : Connection D M) (R' : Connection D' M')
  (f : M →L[ℂ] M') (g : N →L[ℂ] N')

/-- Projection of the connection is compatible with level maps preserving the splitting. -/
theorem projectComplement_natural {L : Representation D N} {L' : Representation D' N'}
    {F : Connection D Q} {F' : Connection D' Q'}
    (s : GradedIso (R.toRepresentation.prod L) F.toRepresentation)
    (s' : GradedIso (R'.toRepresentation.prod L') F'.toRepresentation)
    (u : Q →L[ℂ] Q') (hs : ∀ z, u (s.e z) = s'.e (f.prodMap g z))
    (hd : ∀ y, F'.d (u y) = u (F.d y)) (x : N) :
    (R'.projectComplement L' F' s').d (g x) = g ((R.projectComplement L F s).d x) := by
  have inv (y : Q) : s'.e.symm (u y) = f.prodMap g (s.e.symm y) := by
    apply s'.e.injective
    rw [s'.e.apply_symm_apply, ← hs, s.e.apply_symm_apply]
  have incl : s'.e (0, g x) = u (s.e (0, x)) := by
    rw [hs]
    change _ = s'.e (f 0, g x)
    rw [map_zero]
  change (s'.e.symm (F'.d (s'.e (0, g x)))).2 = g (s.e.symm (F.d (s.e (0, x)))).2
  rw [incl, hd, inv]
  rfl

variable (L : Connection D N) (L' : Connection D' N')

def enlargeMap : ((M × M) × N × N) →L[ℂ] ((M' × M') × N' × N') :=
  (f.prodMap f).prodMap (g.prodMap g)

theorem enlarge_natural (hr : ∀ x, R'.d (f x) = f (R.d x))
    (hl : ∀ y, L'.d (g y) = g (L.d y))
    (hc : ∀ y, L'.act D'.c (g y) = g (L.act D.c y)) (z : (M × M) × N × N) :
    (R'.enlarge L').d (enlargeMap f g z) = enlargeMap f g ((R.enlarge L).d z) := by
  have hshift (x : M) : R'.shift.d (f x) = f (R.shift.d x) := by
    change -R'.d (f x) = f (-R.d x)
    rw [hr, map_neg]
  exact Prod.ext (Prod.ext (hr z.1.1) (hshift z.1.2)) (L.double_natural L' g hl hc z.2)

theorem incl_natural (x : M) :
    enlargeMap f g ((R.closedRetract L).incl x) = (R'.closedRetract L').incl (f x) := by
  change ((f x, f 0), (g 0, g 0)) = ((f x, 0), (0, 0))
  rw [map_zero, map_zero]

theorem retr_natural (z : (M × M) × N × N) :
    f ((R.closedRetract L).retr z) = (R'.closedRetract L').retr (enlargeMap f g z) := rfl

end Connection
end HomDescent.Curved
