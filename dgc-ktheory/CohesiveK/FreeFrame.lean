module

public import CohesiveK.CohesiveFrames

/-!
# Including free twists in the projective coefficient model

Each homogeneous basis element contributes a copy of the regular right
A⁰-module in its specified degree. Extending its rank-one frame gives
the corresponding free A-coordinate. Transport the full twisted
differential through this canonical identification.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Dga

universe u v

variable {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
  {B : Dga k A}

namespace Twisted

variable (T : Twisted B)

abbrev regular (_ : T.index) : Frame B.coefficients B.coefficientsᵐᵒᵖ where
  size := 1
  embed :=
    { toFun x _ := x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  project := LinearMap.proj 0
  split _ := rfl

abbrev projector := extended T.regular T.weight

theorem regular_matrix (x : Index T.regular → A) : matrix T.regular x = x := by
  funext ⟨i, j⟩
  have hj : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  subst j
  rw [matrix_apply]
  simp [regular, Frame.entry, Frame.gen]

/-- Identify a free module with extension of its regular coefficient frames. -/
def coordinate : (T.index → A) ≃ₗ[k] T.projector.V where
  toFun x := ⟨fun i ↦ x i.1, ⟨_, T.regular_matrix (fun i ↦ x i.1)⟩⟩
  invFun y i := y.val ⟨i, (0 : Fin 1)⟩
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext ⟨i, j⟩
    exact congrArg (fun u : Fin 1 ↦ y.val ⟨i, u⟩) (Subsingleton.elim (α := Fin 1) _ j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinate_act (x : T.index → A) (a : A) :
    T.coordinate (act k a x) = T.projector.right a (T.coordinate x) := rfl

theorem coordinate_degree (n : ℤ) (x : T.index → A) :
    (T.coordinate x).val ∈ B.piece (shifts T.regular T.weight) n ↔ x ∈ B.piece T.weight n :=
  ⟨fun h i ↦ h ⟨i, (0 : Fin 1)⟩, fun h i ↦ h i.1⟩

def transported : Module.End k T.projector.V :=
  T.coordinate.toLinearMap.comp (T.D.comp T.coordinate.symm.toLinearMap)

theorem transported_apply (x : T.index → A) :
    T.transported (T.coordinate x) = T.coordinate (T.D x) := by
  simp [transported]

def connection : T.projector.Connection where
  D := T.transported
  degree n y hy := by
    obtain ⟨x, rfl⟩ := T.coordinate.surjective y
    rw [T.transported_apply, T.coordinate_degree]
    exact T.operator.degree _ _ ((T.coordinate_degree n x).mp hy)
  leibniz n y hy a := by
    obtain ⟨x, rfl⟩ := T.coordinate.surjective y
    rw [← T.coordinate_act, T.transported_apply, T.transported_apply,
      T.operator.leibniz n x ((T.coordinate_degree n x).mp hy), map_add, map_smul,
      T.coordinate_act, T.coordinate_act]
  square y := by
    obtain ⟨x, rfl⟩ := T.coordinate.surjective y
    rw [T.transported_apply, T.transported_apply, T.square, map_zero]

end Twisted

/-- The actual bounded projective object attached to a finite free twist. -/
def inclusion (B : Dga k A) (T : Twisted B) : Framed B where
  index := T.index
  degree := T.weight
  M _ := B.coefficientsᵐᵒᵖ
  frame := T.regular
  connection := T.connection

namespace Twisted

variable (T : Twisted B)

/-- The free and projective presentations are isomorphic by closed degree-zero maps. -/
def asSummand : Space.Split T.space (B.cohesive (B.inclusion T)) where
  inc :=
    { map := T.coordinate.toLinearMap
      degree n x hx := (T.coordinate_degree n x).mpr hx
      linear a x := T.coordinate_act x a
      comm x := T.transported_apply x }
  pr :=
    { map := T.coordinate.symm.toLinearMap
      degree n y hy := by
        change T.projector.V at y
        obtain ⟨x, rfl⟩ := T.coordinate.surjective y
        change T.coordinate.symm (T.coordinate x) ∈ B.piece T.weight n
        rw [LinearEquiv.symm_apply_apply]
        exact (T.coordinate_degree n x).mp hy
      linear a y := by
        change T.projector.V at y
        obtain ⟨x, rfl⟩ := T.coordinate.surjective y
        change T.coordinate.symm (T.projector.right a (T.coordinate x)) =
          act k a (T.coordinate.symm (T.coordinate x))
        rw [← T.coordinate_act, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      comm y := by
        change T.projector.V at y
        obtain ⟨x, rfl⟩ := T.coordinate.surjective y
        change T.D (T.coordinate.symm (T.coordinate x)) =
          T.coordinate.symm (T.transported (T.coordinate x))
        rw [T.transported_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] }
  left := T.coordinate.symm_apply_apply

theorem summand_right (x : (B.cohesive (B.inclusion T)).V) :
    T.asSummand.inc.map (T.asSummand.pr.map x) = x :=
  T.coordinate.apply_symm_apply x

end Twisted

namespace Space

variable {X Y Z : Space B}

def Closed.thenMap (f : Closed X Y) (g : Closed Y Z) : Closed X Z where
  map := g.map.comp f.map
  degree n x hx := g.degree n _ (f.degree n x hx)
  linear a x := by rw [LinearMap.comp_apply, f.linear, g.linear, LinearMap.comp_apply]
  comm x := by rw [LinearMap.comp_apply, g.comm, f.comm, LinearMap.comp_apply]

def Split.trans (r : Split X Y) (s : Split Y Z) : Split X Z where
  inc := r.inc.thenMap s.inc
  pr := s.pr.thenMap r.pr
  left x := by
    change r.pr.map (s.pr.map (s.inc.map (r.inc.map x))) = x
    rw [s.left, r.left]

end Space

end CohesiveK.Dga
