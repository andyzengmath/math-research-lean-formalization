module

public import GlobalResolutions.CEPresentation

@[expose] public section

/-!
# The ungraded universal property of the signed presentation

An arbitrary target algebra works here as long as the specified images
satisfy the signed interchange law. This also permits tests of the
presentation before constructing its internal grading.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

variable {T : Type*} [Ring T] [Algebra A T]

def Signed (v : ∀ i, E i →ₗ[A] T) : Prop :=
  ∀ i j x y, v i x * v j y = koszul (degree i * degree j) • (v j y * v i x)

def evaluate (v : ∀ i, E i →ₗ[A] T) : FreeAlgebra A (Σ i, E i) →ₐ[A] T :=
  FreeAlgebra.lift A fun z => v z.1 z.2

theorem evaluate_letter (v : ∀ i, E i →ₗ[A] T) (i) (x : E i) :
    evaluate A E v (letter A E i x) = v i x :=
  FreeAlgebra.lift_ι_apply (fun z : Σ i, E i => v z.1 z.2) ⟨i, x⟩

theorem evaluate_rel (v : ∀ i, E i →ₗ[A] T) (h : Signed A E v)
    {x y} (r : Relation A E x y) : evaluate A E v x = evaluate A E v y := by
  cases r with
  | add => simp only [map_add, evaluate_letter]
  | smul => simp only [map_smul, evaluate_letter]
  | swap i j x y => simp only [map_mul, map_zsmul, evaluate_letter, h i j x y]

def lift (v : ∀ i, E i →ₗ[A] T) (h : Signed A E v) : Split A E →ₐ[A] T :=
  RingQuot.liftAlgHom A ⟨evaluate A E v, fun _ _ => evaluate_rel A E v h⟩

@[simp] theorem lift_symbol (v : ∀ i, E i →ₗ[A] T) (h : Signed A E v) (i) (x : E i) :
    lift A E v h (symbol A E i x) = v i x := by
  change RingQuot.liftAlgHom A ⟨evaluate A E v, fun _ _ => evaluate_rel A E v h⟩
    (RingQuot.mkAlgHom A (Relation A E) (letter A E i x)) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, evaluate_letter]

@[elab_as_elim]
theorem induction {P : Split A E → Prop}
    (coeff : ∀ a, P (algebraMap A (Split A E) a))
    (gen : ∀ i x, P (symbol A E i x))
    (mul : ∀ x y, P x → P y → P (x * y))
    (add : ∀ x y, P x → P y → P (x + y))
    (x : Split A E) : P x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective A (Relation A E) x
  induction y using FreeAlgebra.induction with
  | grade0 a =>
    rw [AlgHom.commutes]
    exact coeff a
  | grade1 z => exact gen z.1 z.2
  | mul x y hx hy =>
    rw [map_mul]
    exact mul _ _ hx hy
  | add x y hx hy =>
    rw [map_add]
    exact add _ _ hx hy

theorem hom_ext {f g : Split A E →ₐ[A] T}
    (h : ∀ i x, f (symbol A E i x) = g (symbol A E i x)) : f = g := by
  apply AlgHom.ext
  intro x
  induction x using induction A E with
  | coeff a => rw [AlgHom.commutes, AlgHom.commutes]
  | gen i y => exact h i y
  | mul _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

end GlobalResolutions.Kernel.CE
