module

public import CohesiveK.ClosedRetract

/-!
# Free twists and projective presentations in the full dg category

Use arbitrary finite homogeneous bases in Definition 2.2. In Definition 2.1
the scalar extension of the finite family of right projectives is computed
by the graded image of the chosen frame. Both presentations give the Hom
complexes of homogeneous right-linear maps.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A} {I : Type} {w : I → ℤ}

/-- All finite free twists, with arbitrary diagonal terms in α. -/
structure Twisted (B : Dga k A) where
  index : Type
  [finite : Fintype index]
  weight : index → ℤ
  α : Module.End k (index → A)
  degree : ∀ n x, x ∈ B.piece weight n → α x ∈ B.piece weight (n + 1)
  linear : ∀ x a, α (act k a x) = act k a (α x)
  mc : ∀ x, B.canonical weight (α x) + α (B.canonical weight x) + α (α x) = 0

attribute [instance] Twisted.finite

theorem scalar_act (c : k) (x : I → A) : act k (algebraMap k A c) x = c • x := by
  funext i
  change x i * algebraMap k A c = c • x i
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

namespace Twisted

variable (T : Twisted B)

/-- The free module of rank one with differential d. -/
def unit (B : Dga k A) : Twisted B where
  index := Unit
  weight _ := 0
  α := 0
  degree _ _ _ := zero_mem _
  linear _ _ := (map_zero _).symm
  mc _ := by simp

def D : Module.End k (T.index → A) := B.canonical T.weight + T.α

theorem operator : B.Operator T.weight T.D := by
  constructor
  · exact fun n x hx ↦ add_mem ((B.canonical_op T.weight).degree n x hx) (T.degree n x hx)
  · intro n x hx a
    rw [D, LinearMap.add_apply, LinearMap.add_apply, (B.canonical_op T.weight).leibniz n x hx,
      T.linear, map_add, add_right_comm]

theorem square (x : T.index → A) : T.D (T.D x) = 0 := by
  simp only [D, LinearMap.add_apply, map_add, B.canonical_square, zero_add]
  rw [← add_assoc, add_comm (T.α (B.canonical T.weight x)), T.mc]

def space : Space B where
  V := T.index → A
  part := B.piece T.weight
  on_parts h := B.on_pieces T.weight h
  right := act k
  unit x := funext fun i ↦ mul_one (x i)
  add_act a b x := funext fun i ↦ mul_add (x i) a b
  mul_act a b x := funext fun i ↦ (mul_assoc (x i) a b).symm
  scalars := scalar_act
  graded _ _ _ _ := B.act_mem T.weight
  D := T.D
  degree := T.operator.degree
  square := T.square
  leibniz := T.operator.leibniz

end Twisted

namespace Projector.Connection

variable [Fintype I] {P : B.Projector w} (C : P.Connection)

/-- The graded image with the given flat connection. -/
def space : Space B where
  V := P.V
  part n := (B.piece w n).comap P.inclusion
  on_parts {W} _ _ {f g} h := by
    have e : f.comp P.retract = g.comp P.retract :=
      B.on_pieces w fun n x hx ↦ h n (P.retract x) (P.degree n x hx)
    apply LinearMap.ext
    intro x
    have a := DFunLike.congr_fun e (P.inclusion x)
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, P.retract_inclusion] at a
  right := P.right
  unit x := Subtype.ext (funext fun i ↦ mul_one (x.val i))
  add_act a b x := Subtype.ext (funext fun i ↦ mul_add (x.val i) a b)
  mul_act a b x := Subtype.ext (funext fun i ↦ (mul_assoc (x.val i) a b).symm)
  scalars c x := Subtype.ext (scalar_act c x.val)
  graded _ _ _ _ hx ha := B.act_mem w hx ha
  D := C.D
  degree := C.degree
  square := C.square
  leibniz := C.leibniz

end Projector.Connection

variable {α : Module.End k (Double I A)}

def merged (α : Module.End k (Double I A)) : Module.End k (I ⊕ I → A) :=
  (merge k).toLinearMap.comp (α.comp (merge k).symm.toLinearMap)

theorem merged_apply (z : Double I A) : merged α (merge k z) = merge k (α z) := by
  simp [merged]

variable [Fintype I]

/-- View the free double of the retract construction as an object of the
entire family of finite free twists. -/
def Twist.object (h : B.Twist w α) : Twisted B where
  index := I ⊕ I
  weight := doubleShifts w
  α := merged α
  degree n x hx := by
    obtain ⟨z, rfl⟩ := (merge k).surjective x
    rw [merged_apply, ← merge_degree]
    exact h.degree n z ((B.merge_degree w n z).mpr hx)
  linear x a := by
    obtain ⟨z, rfl⟩ := (merge k).surjective x
    rw [← merge_act, merged_apply, merged_apply, h.linear, merge_act]
  mc x := by
    obtain ⟨z, rfl⟩ := (merge k).surjective x
    rw [merged_apply, ← merge_base, ← merge_base, merged_apply, merged_apply,
      ← map_add, ← map_add, h.mc, map_zero]

theorem Twist.object_d (h : B.Twist w α) (z : Double I A) :
    h.object.D (merge k z) = merge k ((B.base w + α) z) := by
  change B.canonical (doubleShifts w) (merge k z) + merged α (merge k z) = _
  rw [← merge_base, merged_apply, LinearMap.add_apply, map_add]

namespace Projector.Connection

variable {P : B.Projector w} {C : P.Connection}

/-- A retraction of a doubled twist is a closed splitting in the full dg category. -/
def Retraction.toSplit (r : C.Retraction α) (h : B.Twist w α) :
    Space.Split C.space h.object.space where
  inc :=
    { map := (merge k).toLinearMap.comp r.embed
      degree n x hx := (B.merge_degree w n _).mp (r.embed_degree n x hx)
      linear a x := by
        change P.V at x
        change merge k (r.embed (P.right a x)) = act k a (merge k (r.embed x))
        rw [r.embed_linear, merge_act]
      comm x := by
        change P.V at x
        change h.object.D (merge k (r.embed x)) = merge k (r.embed (C.D x))
        rw [h.object_d, r.embed_closed] }
  pr :=
    { map := r.project.comp (merge k).symm.toLinearMap
      degree n x hx := by
        change I ⊕ I → A at x
        change x ∈ B.piece (doubleShifts w) n at hx
        apply r.project_degree
        apply (B.merge_degree w n _).mpr
        change merge k ((merge k).symm x) ∈ B.piece (doubleShifts w) n
        rwa [LinearEquiv.apply_symm_apply]
      linear a x := by
        change r.project ((merge k).symm (act k a x)) =
          P.right a (r.project ((merge k).symm x))
        obtain ⟨z, rfl⟩ := (merge k).surjective x
        rw [← merge_act, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          r.project_linear]
      comm x := by
        change C.D (r.project ((merge k).symm x)) = r.project ((merge k).symm (h.object.D x))
        obtain ⟨z, rfl⟩ := (merge k).surjective x
        rw [h.object_d, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
          r.project_closed] }
  left x := by
    change P.V at x
    change r.project ((merge k).symm (merge k (r.embed x))) = x
    rw [LinearEquiv.symm_apply_apply, r.split]

end Projector.Connection

/-- A bounded coefficient family with its finite projective frames and
flat connection on the extension of scalars. -/
structure Framed (B : Dga k A) where
  index : Type
  [finite : Fintype index]
  degree : index → ℤ
  M : index → Type v
  [add : ∀ i, AddCommGroup (M i)]
  [mod : ∀ i, Module B.coefficientsᵐᵒᵖ (M i)]
  [fg : ∀ i, Module.Finite B.coefficientsᵐᵒᵖ (M i)]
  [projective : ∀ i, Module.Projective B.coefficientsᵐᵒᵖ (M i)]
  frame : ∀ i, Frame B.coefficients (M i)
  connection : (extended frame degree).Connection

attribute [instance] Framed.finite Framed.add Framed.mod Framed.fg Framed.projective

/-- The full family of bounded projective presentations of Definition 2.1. -/
def cohesive (B : Dga k A) (E : Framed B) : Space B := E.connection.space

end CohesiveK.Dga
