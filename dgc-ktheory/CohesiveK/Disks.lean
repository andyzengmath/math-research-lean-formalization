module

public import CohesiveK.Shifted

/-!
# Shifting a flat connection in the strict presentation

The identity disk is acyclic and contains the upper stalk. This gives the
Grothendieck shift relation in every integer degree.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} [Fintype ι] {J : Type w}
  {A : Positive k ι J} (n : ℤ) (M : A.Heart)

/-- Two copies acted on diagonally. -/
abbrev double : A.Heart where
  V := M.V × M.V
  X a := (M.X a).prodMap (M.X a)
  rel r hr := by
    let X := fun i ↦ (M.X i).prodMap (M.X i)
    have vanish (p : M.V × M.V →ₗ[k] M.V) (h : ∀ i x, M.X i (p x) = p (X i x)) (x) :
        p (FreeAlgebra.lift k X r x) = 0 := by
      rw [← intertwine_eval h, M.rel r hr, LinearMap.zero_apply]
    apply LinearMap.ext
    intro x
    exact Prod.ext (vanish (fst k _ _) (fun _ _ ↦ rfl) x)
      (vanish (snd k _ _) (fun _ _ ↦ rfl) x)

/-- An identity differential in degrees n and n+1. -/
abbrev diskComplex (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] :
    Cubic.Twist.Complexes k :=
  ⟨Cubic.Twist.disk n (0 : Module.End k V), by
    constructor
    · ext <;> simp [Cubic.Twist.disk]
    · ext <;> simp [Cubic.Twist.disk]⟩

/-- Put the same flat connection on both terms of the identity disk. -/
abbrev disk : Bounded A where
  C := diskComplex (k := k) n M.V
  θ := linearPart A (diskComplex (k := k) n M.V).val (double M).X
  degree a i x hx := by
    cases a with
    | inl a =>
      rw [linearPart_coeff]
      simp only [Positive.drop, dropBy, Nat.cast_zero, sub_zero]
      exact Cubic.Twist.sign_mem (A := (diskComplex (k := k) n M.V).val) (n := i)
        (v := (double M).X a x) ⟨Cubic.Twist.axis_map (M.X a) hx.1,
          Cubic.Twist.axis_map (M.X a) hx.2⟩
    | inr j =>
      rw [linearPart_higher]
      exact zero_mem _
  flat := by
    apply (linearPart_flat_iff A (diskComplex (k := k) n M.V).val (double M).X ?_ ?_).mpr
    · exact (double M).rel
    · rintro i ⟨x, y⟩
      change ((0 : M.V), M.X i x) = (M.X i 0, M.X i x)
      rw [map_zero]
    · rintro i ⟨x, y⟩
      exact Prod.ext (map_smul (M.X i) ((-1 : k) ^ n) x).symm
        (map_smul (M.X i) ((-1 : k) ^ (n + 1)) y).symm

theorem disk_sequence : ShortExact (stalk (n + 1) M) (disk n M) (stalk n M) := by
  let i := inr k M.V M.V
  let p := fst k M.V M.V
  have hi : Cubic.Twist.Strict (stalk (n + 1) M).M (disk n M).M i :=
    chain (C := (stalk (n + 1) M).C) (D := (disk n M).C) (f := i)
      (fun _ _ h ↦ ⟨zero_mem _, h⟩) (fun _ ↦ rfl)
  have hp : Cubic.Twist.Strict (disk n M).M (stalk n M).M p :=
    chain (C := (disk n M).C) (D := (stalk n M).C) (f := p)
      (fun _ _ h ↦ h.1) (fun _ ↦ rfl)
  refine ⟨i, p, ⟨hi, ?_⟩, ⟨hp, ?_⟩, fun _ _ h ↦ congrArg Prod.snd h, Exact.inr_fst,
    fun x ↦ ⟨(x, 0), rfl⟩⟩
  · apply linearPart_map (A := A) (C := (stalk (n + 1) M).M) (D := (disk n M).M)
      (X := M.X) (Y := (double M).X) (f := i) hi
    exact fun a x ↦ Prod.ext (map_zero (M.X a)) rfl
  · exact linearPart_map (A := A) (C := (disk n M).M) (D := (stalk n M).M)
      (X := (double M).X) (Y := M.X) (f := p) hp (fun _ _ ↦ rfl)

theorem stalk_succ : cls (stalk (n + 1) M) = -cls (stalk n M) :=
  eq_neg_of_add_eq_zero_left ((disk_sequence n M).add.symm.trans
    ((disk n M).vanish (Cubic.Twist.disk_acyclic n (0 : Module.End k M.V))))

theorem stalk_class :
    cls (stalk n M) = if Even n then inclusion A (Rep.cls M) else -inclusion A (Rep.cls M) := by
  rw [inclusion_cls]
  have flip (j : ℤ) (z : K₀ A) :
      (if Even (j + 1) then z else -z) = -(if Even j then z else -z) := by
    by_cases h : Even j <;> simp [h]
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [stalk_succ, ih, flip]
  | pred i ih =>
    have step := stalk_succ (-(i : ℤ) - 1) M
    have parity := flip (-(i : ℤ) - 1) (cls (stalk 0 M))
    rw [sub_add_cancel] at step parity
    exact neg_inj.mp (step.symm.trans (ih.trans parity))

end CohesiveK.Bounded
