module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Tactic.Abel

/-!
# The group `K₀` of a ring

For a possibly noncommutative unital ring `R`, `KZero R` is the Grothendieck group of idempotent
matrices of all finite sizes. Two idempotents are identified when `p = u * v` and `q = v * u` for
rectangular matrices `u` and `v`, and addition is block sum. `BanachK.Projective` identifies these
classes, the elements of `ProjClass R`, with isomorphism classes of finitely generated projective
modules.

The main facts used later are:

* `KZero.exists_eq_cls_sub`: every element is the class of an idempotent minus the class of an
  identity matrix;
* `KZero.cls_eq_cls_iff`: two classes agree exactly when the idempotents become equivalent after
  adding one identity block.
-/

@[expose] public section

namespace BanachK

open Matrix

universe u v w

variable {R : Type u} [Ring R] {S : Type v} [Ring S] {T : Type w} [Ring T]
variable {l m n m' n' : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype m'] [Fintype n']

/-- The relation `p = u * v` and `q = v * u`, for some rectangular matrices `u` and `v`, between
square matrices `p` and `q` which may have different sizes. On idempotent matrices it is an
equivalence relation. -/
def IdemEquiv (p : Matrix m m R) (q : Matrix n n R) : Prop :=
  ∃ (u : Matrix m n R) (v : Matrix n m R), u * v = p ∧ v * u = q

namespace IdemEquiv

variable {p : Matrix m m R} {q : Matrix n n R} {r : Matrix l l R}
variable {p' : Matrix m' m' R} {q' : Matrix n' n' R}

theorem refl (hp : IsIdempotentElem p) : IdemEquiv p p := ⟨p, p, hp, hp⟩

theorem symm (h : IdemEquiv p q) : IdemEquiv q p :=
  let ⟨u, v, h₁, h₂⟩ := h
  ⟨v, u, h₂, h₁⟩

theorem trans (hp : IsIdempotentElem p) (hr : IsIdempotentElem r) (h₁ : IdemEquiv p q)
    (h₂ : IdemEquiv q r) : IdemEquiv p r := by
  obtain ⟨u, v, huv, hvu⟩ := h₁
  obtain ⟨w, z, hwz, hzw⟩ := h₂
  refine ⟨u * w, z * v, ?_, ?_⟩
  · calc u * w * (z * v) = u * (w * z) * v := by simp only [Matrix.mul_assoc]
      _ = (u * v) * (u * v) := by rw [hwz, ← hvu]; simp only [Matrix.mul_assoc]
      _ = p := by rw [huv]; exact hp
  · calc z * v * (u * w) = z * (v * u) * w := by simp only [Matrix.mul_assoc]
      _ = (z * w) * (z * w) := by rw [hvu, ← hwz]; simp only [Matrix.mul_assoc]
      _ = r := by rw [hzw]; exact hr

theorem map (f : R →+* S) (h : IdemEquiv p q) : IdemEquiv (p.map f) (q.map f) := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  exact ⟨u.map f, v.map f, Matrix.map_mul.symm, Matrix.map_mul.symm⟩

/-- The witnesses can be chosen in the corners cut out by the two idempotents. -/
theorem exists_normalized (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : IdemEquiv p q) : ∃ (u : Matrix m n R) (v : Matrix n m R),
      u * v = p ∧ v * u = q ∧ p * u = u ∧ u * q = u ∧ q * v = v ∧ v * p = v := by
  obtain ⟨u, v, huv, hvu⟩ := h
  have hpu : p * u = u * q := by rw [← huv, ← hvu, Matrix.mul_assoc]
  have hvp : v * p = q * v := by rw [← huv, ← hvu, Matrix.mul_assoc]
  refine ⟨p * u, v * p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc p * u * (v * p) = p * (u * v) * p := by simp only [Matrix.mul_assoc]
      _ = p := by rw [huv, hp.eq, hp.eq]
  · calc v * p * (p * u) = v * (p * p) * u := by simp only [Matrix.mul_assoc]
      _ = (v * u) * q := by rw [hp.eq, Matrix.mul_assoc, hpu, Matrix.mul_assoc]
      _ = q := by rw [hvu, hq.eq]
  · rw [← Matrix.mul_assoc, hp.eq]
  · rw [hpu, Matrix.mul_assoc, hq.eq]
  · rw [hvp, ← Matrix.mul_assoc, hq.eq]
  · rw [Matrix.mul_assoc, hp.eq]

theorem submatrix (hp : IsIdempotentElem p) (e : n ≃ m) : IdemEquiv p (p.submatrix e e) := by
  refine ⟨p.submatrix id e, p.submatrix e id, ?_, ?_⟩
  · rw [Matrix.submatrix_mul_equiv, hp.eq, Matrix.submatrix_id_id]
  · rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hp.eq]

theorem fromBlocks (h₁ : IdemEquiv p q) (h₂ : IdemEquiv p' q') :
    IdemEquiv (Matrix.fromBlocks p 0 0 p') (Matrix.fromBlocks q 0 0 q') := by
  obtain ⟨u, v, rfl, rfl⟩ := h₁
  obtain ⟨u', v', rfl, rfl⟩ := h₂
  exact ⟨Matrix.fromBlocks u 0 0 u', Matrix.fromBlocks v 0 0 v',
    by simp [fromBlocks_multiply], by simp [fromBlocks_multiply]⟩

theorem fromBlocks_comm (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IdemEquiv (Matrix.fromBlocks p 0 0 q) (Matrix.fromBlocks q 0 0 p) :=
  ⟨Matrix.fromBlocks 0 p q 0, Matrix.fromBlocks 0 q p 0,
    by simp [fromBlocks_multiply, hp.eq, hq.eq], by simp [fromBlocks_multiply, hp.eq, hq.eq]⟩

theorem fromBlocks_zero (hp : IsIdempotentElem p) :
    IdemEquiv (Matrix.fromBlocks p 0 0 (0 : Matrix n n R)) p :=
  ⟨Matrix.fromRows p 0, Matrix.fromCols p 0, by rw [fromRows_mul_fromCols]; simp [hp.eq],
    by simp [fromCols_mul_fromRows, hp.eq]⟩

theorem zero_fromBlocks (hp : IsIdempotentElem p) :
    IdemEquiv (Matrix.fromBlocks (0 : Matrix n n R) 0 0 p) p :=
  ⟨Matrix.fromRows 0 p, Matrix.fromCols 0 p, by rw [fromRows_mul_fromCols]; simp [hp.eq],
    by simp [fromCols_mul_fromRows, hp.eq]⟩

theorem fromBlocks_one_sub [DecidableEq m] (hp : IsIdempotentElem p) :
    IdemEquiv (Matrix.fromBlocks p 0 0 (1 - p)) (1 : Matrix m m R) :=
  ⟨Matrix.fromRows p (1 - p), Matrix.fromCols p (1 - p),
    by rw [fromRows_mul_fromCols]; simp [hp.eq, hp.one_sub.eq, mul_sub, sub_mul],
    by simp [fromCols_mul_fromRows, hp.eq, hp.one_sub.eq]⟩

/-- Conjugate idempotents are equivalent. -/
theorem of_isConj [DecidableEq m] {q : Matrix m m R} (hp : IsIdempotentElem p)
    (h : IsConj p q) : IdemEquiv p q := by
  obtain ⟨g, hg⟩ := h
  refine ⟨p * g⁻¹.val, g.val * p, ?_, ?_⟩
  · rw [mul_assoc, Units.inv_mul_cancel_left, hp.eq]
  · rw [mul_assoc, hp.mul_self_mul, ← mul_assoc, hg.eq, Units.mul_inv_cancel_right]

end IdemEquiv

theorem isIdempotentElem_fromBlocks_iff {p : Matrix m m R} {q : Matrix n n R} :
    IsIdempotentElem (Matrix.fromBlocks p 0 0 q) ↔ IsIdempotentElem p ∧ IsIdempotentElem q := by
  simp [IsIdempotentElem, fromBlocks_multiply, fromBlocks_inj]

theorem isIdempotentElem_fromBlocks {p : Matrix m m R} {q : Matrix n n R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    IsIdempotentElem (Matrix.fromBlocks p 0 0 q) :=
  isIdempotentElem_fromBlocks_iff.2 ⟨hp, hq⟩

theorem isIdempotentElem_map {p : Matrix m m R} (f : R →+* S) (hp : IsIdempotentElem p) :
    IsIdempotentElem (p.map f) := by
  rw [IsIdempotentElem, ← Matrix.map_mul, hp.eq]

theorem isIdempotentElem_submatrix {p : Matrix m m R} (hp : IsIdempotentElem p) (e : n ≃ m) :
    IsIdempotentElem (p.submatrix e e) := by
  rw [IsIdempotentElem, Matrix.submatrix_mul_equiv, hp.eq]

/-- Conjugates of idempotents are idempotent. -/
theorem isIdempotentElem_conj {M : Type*} [Monoid M] {p : M} (hp : IsIdempotentElem p) (g : Mˣ) :
    IsIdempotentElem (g.val * p * g⁻¹.val) := by
  simp [IsIdempotentElem, mul_assoc, hp.mul_self_mul]

omit [Fintype m] [Fintype n] in
theorem map_fromBlocks_diag (f : R →+* S) (p : Matrix m m R) (q : Matrix n n R) :
    (Matrix.fromBlocks p 0 0 q).map f = Matrix.fromBlocks (p.map f) 0 0 (q.map f) := by
  rw [fromBlocks_map, Matrix.map_zero f f.map_zero, Matrix.map_zero f f.map_zero]

omit [Fintype m] [Fintype n] in
theorem map_fromBlocks_one [DecidableEq n] (f : R →+* S) (p : Matrix m m R) :
    (Matrix.fromBlocks p 0 0 (1 : Matrix n n R)).map f = Matrix.fromBlocks (p.map f) 0 0 1 := by
  rw [map_fromBlocks_diag, Matrix.map_one f f.map_zero f.map_one]

/-- An idempotent matrix of some finite size over `R`. -/
structure IdemMatrix (R : Type u) [Ring R] where
  /-- The size of the matrix. -/
  size : ℕ
  /-- The matrix. -/
  mat : Matrix (Fin size) (Fin size) R
  /-- The matrix is idempotent. -/
  idem : IsIdempotentElem mat

instance IdemMatrix.setoid (R : Type u) [Ring R] : Setoid (IdemMatrix R) where
  r p q := IdemEquiv p.mat q.mat
  iseqv :=
    { refl := fun p ↦ .refl p.idem
      symm := fun h ↦ h.symm
      trans := fun {p _ r} h₁ h₂ ↦ h₁.trans p.idem r.idem h₂ }

/-- Equivalence classes of idempotent matrices over `R`. -/
def ProjClass (R : Type u) [Ring R] : Type u := Quotient (IdemMatrix.setoid R)

namespace ProjClass

/-- The class of an idempotent matrix with an arbitrary finite index type. -/
noncomputable def mk (p : Matrix m m R) (hp : IsIdempotentElem p) : ProjClass R :=
  Quotient.mk _ ⟨Fintype.card m, p.submatrix (Fintype.equivFin m).symm (Fintype.equivFin m).symm,
    isIdempotentElem_submatrix hp _⟩

theorem mk_eq_mk {p : Matrix m m R} {q : Matrix n n R} {hp : IsIdempotentElem p}
    {hq : IsIdempotentElem q} : mk p hp = mk q hq ↔ IdemEquiv p q := by
  have h₁ := IdemEquiv.submatrix hp (Fintype.equivFin m).symm
  have h₂ := IdemEquiv.submatrix hq (Fintype.equivFin n).symm
  have h₁' := isIdempotentElem_submatrix hp (Fintype.equivFin m).symm
  have h₂' := isIdempotentElem_submatrix hq (Fintype.equivFin n).symm
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : IdemEquiv (p.submatrix (Fintype.equivFin m).symm (Fintype.equivFin m).symm)
        (q.submatrix (Fintype.equivFin n).symm (Fintype.equivFin n).symm) := Quotient.exact h
    exact (h₁.trans hp h₂' h').trans hp hq h₂.symm
  · exact Quotient.sound ((h₁.symm.trans h₁' hq h).trans h₁' h₂' h₂)

theorem mk_eq_quotient (p : IdemMatrix R) :
    mk p.mat p.idem = (Quotient.mk _ p : ProjClass R) :=
  Quotient.sound (IdemEquiv.submatrix p.idem _).symm

theorem ind {P : ProjClass R → Prop}
    (h : ∀ (k : ℕ) (p : Matrix (Fin k) (Fin k) R) (hp : IsIdempotentElem p), P (mk p hp))
    (x : ProjClass R) : P x := by
  induction x using Quotient.inductionOn with
  | h p => rw [← mk_eq_quotient p]; exact h _ _ _

noncomputable instance : Add (ProjClass R) where
  add := Quotient.lift₂
    (fun p q ↦ mk (Matrix.fromBlocks p.mat 0 0 q.mat) (isIdempotentElem_fromBlocks p.idem q.idem))
    fun _ _ _ _ h₁ h₂ ↦ mk_eq_mk.2 (IdemEquiv.fromBlocks h₁ h₂)

noncomputable instance : Zero (ProjClass R) where
  zero := mk (0 : Matrix (Fin 0) (Fin 0) R) .zero

theorem zero_def : (0 : ProjClass R) = mk (0 : Matrix (Fin 0) (Fin 0) R) .zero := rfl

theorem mk_add_mk (p : Matrix m m R) (q : Matrix n n R) (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    mk p hp + mk q hq = mk (Matrix.fromBlocks p 0 0 q) (isIdempotentElem_fromBlocks hp hq) :=
  (mk_eq_mk (hp := isIdempotentElem_fromBlocks (isIdempotentElem_submatrix hp _)
    (isIdempotentElem_submatrix hq _))).2
      (IdemEquiv.fromBlocks (IdemEquiv.submatrix hp _).symm (IdemEquiv.submatrix hq _).symm)

noncomputable instance : AddCommMonoid (ProjClass R) where
  add_assoc x y z := by
    induction x using ind with | h _ p hp
    induction y using ind with | h _ q hq
    induction z using ind with | h _ r hr
    rw [mk_add_mk, mk_add_mk, mk_add_mk, mk_add_mk, mk_eq_mk]
    have h := IdemEquiv.submatrix (isIdempotentElem_fromBlocks (isIdempotentElem_fromBlocks hp hq)
      hr) (Equiv.sumAssoc _ _ _).symm
    convert h using 1
    ext (i | i | i) (j | j | j) <;> rfl
  zero_add x := by
    induction x using ind with | h _ p hp
    rw [zero_def, mk_add_mk, mk_eq_mk]
    exact .zero_fromBlocks hp
  add_zero x := by
    induction x using ind with | h _ p hp
    rw [zero_def, mk_add_mk, mk_eq_mk]
    exact .fromBlocks_zero hp
  add_comm x y := by
    induction x using ind with | h _ p hp
    induction y using ind with | h _ q hq
    rw [mk_add_mk, mk_add_mk, mk_eq_mk]
    exact .fromBlocks_comm hp hq
  nsmul := nsmulRec

/-- Functoriality of classes of idempotent matrices. -/
noncomputable def map (f : R →+* S) : ProjClass R →+ ProjClass S where
  toFun := Quotient.lift (fun p ↦ mk (p.mat.map f) (isIdempotentElem_map f p.idem))
    fun _ _ h ↦ mk_eq_mk.2 (IdemEquiv.map f h)
  map_zero' := mk_eq_mk.2 ⟨0, 0, by ext i; exact i.elim0, by ext i; exact i.elim0⟩
  map_add' x y := by
    induction x using Quotient.inductionOn with | h p
    induction y using Quotient.inductionOn with | h q
    change mk _ _ = mk _ _ + mk _ _
    rw [mk_add_mk, mk_eq_mk]
    have h := (IdemEquiv.submatrix (isIdempotentElem_fromBlocks p.idem q.idem)
      (Fintype.equivFin (Fin p.size ⊕ Fin q.size)).symm).map f
    simpa [Matrix.fromBlocks_map] using h.symm

theorem map_mk (f : R →+* S) (p : Matrix m m R) (hp : IsIdempotentElem p) :
    map f (mk p hp) = mk (p.map f) (isIdempotentElem_map f hp) :=
  (mk_eq_mk (hp := isIdempotentElem_map f (isIdempotentElem_submatrix hp _))).2
    ((IdemEquiv.submatrix hp _).map f).symm

end ProjClass

/-- The group `K₀(R)`: the Grothendieck group of idempotent matrices over `R`. -/
abbrev KZero (R : Type u) [Ring R] : Type u := Algebra.GrothendieckAddGroup (ProjClass R)

namespace KZero

/-- The class in `K₀(R)` of an idempotent matrix. -/
noncomputable def cls (p : Matrix m m R) (hp : IsIdempotentElem p) : KZero R :=
  Algebra.GrothendieckAddGroup.of (ProjClass.mk p hp)

/-- The class of the free module of rank `k`. -/
noncomputable def free (R : Type u) [Ring R] (k : ℕ) : KZero R :=
  cls (1 : Matrix (Fin k) (Fin k) R) IsIdempotentElem.one

theorem cls_eq_of_equiv {p : Matrix m m R} {q : Matrix n n R} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (h : IdemEquiv p q) : cls p hp = cls q hq := by
  rw [cls, cls, ProjClass.mk_eq_mk.2 h]

theorem cls_add_cls (p : Matrix m m R) (q : Matrix n n R) (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) :
    cls p hp + cls q hq = cls (Matrix.fromBlocks p 0 0 q) (isIdempotentElem_fromBlocks hp hq) := by
  rw [cls, cls, cls, ← ProjClass.mk_add_mk p q hp hq, map_add]

theorem cls_fromBlocks (p : Matrix m m R) (q : Matrix n n R)
    (h : IsIdempotentElem (Matrix.fromBlocks p 0 0 q)) :
    cls (Matrix.fromBlocks p 0 0 q) h = cls p (isIdempotentElem_fromBlocks_iff.1 h).1 +
      cls q (isIdempotentElem_fromBlocks_iff.1 h).2 :=
  (cls_add_cls p q _ _).symm

theorem cls_fromBlocks_one (p : Matrix m m R) (k : ℕ)
    (h : IsIdempotentElem (Matrix.fromBlocks p 0 0 (1 : Matrix (Fin k) (Fin k) R))) :
    cls _ h = cls p (isIdempotentElem_fromBlocks_iff.1 h).1 + free R k :=
  cls_fromBlocks p 1 h

theorem cls_one [DecidableEq m] :
    cls (1 : Matrix m m R) IsIdempotentElem.one = free R (Fintype.card m) := by
  refine cls_eq_of_equiv _ _ ?_
  have h := IdemEquiv.submatrix (R := R) (p := (1 : Matrix m m R)) IsIdempotentElem.one
    (Fintype.equivFin m).symm
  simpa using h

theorem cls_add_cls_one_sub [DecidableEq m] (p : Matrix m m R) (hp : IsIdempotentElem p) :
    cls p hp + cls (1 - p) hp.one_sub = free R (Fintype.card m) := by
  rw [cls_add_cls, ← cls_one]
  exact cls_eq_of_equiv _ _ (.fromBlocks_one_sub hp)

/-- Two classes agree exactly when the idempotents become equivalent after adding an identity
block of the same size to both. -/
theorem cls_eq_cls_iff {p : Matrix m m R} {q : Matrix n n R} {hp : IsIdempotentElem p}
    {hq : IsIdempotentElem q} : cls p hp = cls q hq ↔
      ∃ k : ℕ, IdemEquiv (Matrix.fromBlocks p 0 0 (1 : Matrix (Fin k) (Fin k) R))
        (Matrix.fromBlocks q 0 0 (1 : Matrix (Fin k) (Fin k) R)) := by
  constructor
  · intro h
    obtain ⟨⟨c, _⟩, hc⟩ :=
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjClass R))).eq_iff_exists.1 h
    induction c using ProjClass.ind with | h k r hr
    refine ⟨k, (ProjClass.mk_eq_mk (hp := isIdempotentElem_fromBlocks hp .one)
      (hq := isIdempotentElem_fromBlocks hq .one)).1 ?_⟩
    have h1 : ProjClass.mk r hr + ProjClass.mk (1 - r) hr.one_sub
        = ProjClass.mk (1 : Matrix (Fin k) (Fin k) R) .one := by
      rw [ProjClass.mk_add_mk]
      exact ProjClass.mk_eq_mk.2 (.fromBlocks_one_sub hr)
    rw [← ProjClass.mk_add_mk p 1 hp .one, ← ProjClass.mk_add_mk q 1 hq .one, ← h1]
    calc ProjClass.mk p hp + (ProjClass.mk r hr + ProjClass.mk (1 - r) hr.one_sub)
        = (ProjClass.mk r hr + ProjClass.mk p hp) + ProjClass.mk (1 - r) hr.one_sub := by abel
      _ = (ProjClass.mk r hr + ProjClass.mk q hq) + ProjClass.mk (1 - r) hr.one_sub := by rw [hc]
      _ = _ := by abel
  · rintro ⟨k, h⟩
    have h' := cls_eq_of_equiv (isIdempotentElem_fromBlocks hp .one)
      (isIdempotentElem_fromBlocks hq .one) h
    rw [cls_fromBlocks_one, cls_fromBlocks_one] at h'
    exact add_right_cancel h'

/-- Every element of `K₀(R)` is the class of an idempotent minus a free class. -/
theorem exists_eq_cls_sub (x : KZero R) : ∃ (k : ℕ) (p : Matrix (Fin k) (Fin k) R)
    (hp : IsIdempotentElem p) (j : ℕ), x = cls p hp - free R j := by
  obtain ⟨⟨a, b, _⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (ProjClass R))).surj x
  have hab : x = Algebra.GrothendieckAddGroup.of a - Algebra.GrothendieckAddGroup.of b :=
    eq_sub_of_add_eq h
  induction a using ProjClass.ind with | h ka p hp
  induction b using ProjClass.ind with | h kb q hq
  have key : x = cls (Matrix.fromBlocks p 0 0 (1 - q))
      (isIdempotentElem_fromBlocks hp hq.one_sub) - free R kb := by
    have h := cls_add_cls_one_sub q hq
    rw [Fintype.card_fin] at h
    rw [cls_fromBlocks, ← h, hab]
    simp only [cls]
    abel
  let e : Fin (ka + kb) ≃ Fin ka ⊕ Fin kb := finSumFinEquiv.symm
  refine ⟨ka + kb, _, isIdempotentElem_submatrix
    (isIdempotentElem_fromBlocks hp hq.one_sub) e, kb, ?_⟩
  rw [key, cls_eq_of_equiv _ _ (.submatrix (isIdempotentElem_fromBlocks hp hq.one_sub) e)]

/-- Functoriality of `K₀`. -/
noncomputable def map (f : R →+* S) : KZero R →+ KZero S :=
  Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp (ProjClass.map f))

@[simp]
theorem map_cls (f : R →+* S) (p : Matrix m m R) (hp : IsIdempotentElem p) :
    map f (cls p hp) = cls (p.map f) (isIdempotentElem_map f hp) :=
  (AddSubmonoid.LocalizationMap.lift_eq _ _ _).trans
    (congrArg Algebra.GrothendieckAddGroup.of (ProjClass.map_mk f p hp))

@[simp]
theorem map_free (f : R →+* S) (k : ℕ) : map f (free R k) = free S k := by
  rw [free, free, map_cls]
  congr 1
  exact Matrix.map_one f f.map_zero f.map_one

@[simp]
theorem map_id (x : KZero R) : map (RingHom.id R) x = x := by
  obtain ⟨k, p, hp, j, rfl⟩ := exists_eq_cls_sub x
  rw [map_sub, map_cls, map_free]
  congr 2

theorem map_map (g : S →+* T) (f : R →+* S) (x : KZero R) :
    map g (map f x) = map (g.comp f) x := by
  obtain ⟨k, p, hp, j, rfl⟩ := exists_eq_cls_sub x
  simp only [map_sub, map_cls, map_free, Matrix.map_map]
  congr 2

/-- If `g (f a) = k a` for all `a`, then `K₀(g)` after `K₀(f)` is `K₀(k)`. -/
theorem map_map_of_eq {f : R →+* S} {g : S →+* T} {k : R →+* T} (h : ∀ a, g (f a) = k a)
    (x : KZero R) : map g (map f x) = map k x := by
  rw [map_map, RingHom.ext (f := g.comp f) h]

/-- `K₀` of a commutative square of rings is a commutative square. -/
theorem map_map_comm {S' : Type*} [Ring S'] {f : R →+* S} {g : S →+* T} {f' : R →+* S'}
    {g' : S' →+* T} (h : ∀ a, g (f a) = g' (f' a)) (x : KZero R) :
    map g (map f x) = map g' (map f' x) := by
  rw [map_map_of_eq (k := g'.comp f') h, map_map]

/-- The image of `[p] - [Rᵏ]` under `f` vanishes exactly when `p` and the identity matrix of size
`k` become equivalent over `S` after adding one identity block. -/
theorem map_cls_sub_free_eq_zero_iff (f : R →+* S) {p : Matrix m m R} (hp : IsIdempotentElem p)
    (k : ℕ) : map f (cls p hp - free R k) = 0 ↔ ∃ a : ℕ,
      IdemEquiv ((Matrix.fromBlocks p 0 0 (1 : Matrix (Fin a) (Fin a) R)).map f)
        ((Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) R) 0 0
          (1 : Matrix (Fin a) (Fin a) R)).map f) := by
  simp only [map_sub, map_free, sub_eq_zero, map_cls, map_fromBlocks_one,
    Matrix.map_one _ (map_zero f) (map_one f)]
  exact cls_eq_cls_iff

end KZero

end BanachK
