module

public import CohesiveK.Triangle

/-!
# Extension and projection on the cubic example

An ordinary coefficient complex is a bounded graded space with only δ. We present its
Grothendieck group by short exact sequences and acyclic complexes, and compute it via
Euler characteristic. Extension of scalars and projection are defined on objects before
passing to virtual classes.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function Module

universe u

variable {k : Type u} [Field k]

/-- An ordinary complex, realized inside the twists by setting X and Y to zero. -/
abbrev Complexes (k : Type u) [Field k] := {A : Twist k // A.X = 0 ∧ A.Y = 0}

/-- Keep the graded space and the coefficient differential. -/
def underlying (A : Twist k) : Complexes k :=
  ⟨{ A with
      X := 0
      Y := 0
      X_mem := fun _ _ _ ↦ zero_mem _
      Y_mem := fun _ _ _ ↦ zero_mem _
      horizontal := fun _ ↦ map_zero _
      curvature := fun v ↦ by simp }, rfl, rfl⟩

theorem underlying_val (Z : Complexes k) : underlying Z.val = Z := by
  obtain ⟨@⟨V, g, m, fd, piece, support, bounded, spans, proj, proj_on, sign, sign_on,
    δ, X, Y, hd, hx, hy, sq, comm, curv⟩, hX, hY⟩ := Z
  change X = (0 : Module.End k V) at hX
  change Y = (0 : Module.End k V) at hY
  subst X Y
  rfl

theorem Strict.underlying_map {A B : Twist k} {f : A.V →ₗ[k] B.V} (h : Strict A B f) :
    Strict A.underlying.val B.underlying.val f :=
  ⟨h.graded, h.δ, fun _ ↦ (map_zero f).symm, fun _ ↦ (map_zero f).symm⟩

theorem ShortExact.underlying_sequence {A B C : Twist k} (h : ShortExact A B C) :
    ShortExact A.underlying.val B.underlying.val C.underlying.val := by
  obtain ⟨i, p, fi, fp, inj, he, surj⟩ := h
  exact ⟨i, p, fi.underlying_map, fp.underlying_map, inj, he, surj⟩

/-- Ordinary bounded complexes with all exact sequences and the acyclic relations. -/
def complexRelations (k : Type u) [Field k] : Relations (Complexes k) where
  sequence A B C := ShortExact A.val B.val C.val
  null A := Acyclic A.val

abbrev ComplexK₀ (k : Type u) [Field k] := (complexRelations k).K₀

abbrev complexClass (Z : Complexes k) : ComplexK₀ k := (complexRelations k).cls Z

/-- Regard the coefficients as a free graded module over the cubic dga. -/
def extendScalars (k : Type u) [Field k] : ComplexK₀ k →+ K₀ k :=
  (complexRelations k).descend (fun Z ↦ cls Z.val)
    (fun _ _ _ h ↦ ShortExact.add h) (fun _ h ↦ Acyclic.vanish h)

/-- Reduction along the augmentation. -/
def reduce (k : Type u) [Field k] : K₀ k →+ ComplexK₀ k :=
  (relations k).descend (fun A ↦ complexClass A.underlying)
    (fun _ _ _ h ↦ (complexRelations k).additivity (ShortExact.underlying_sequence h))
    (fun _ h ↦ (complexRelations k).vanish h)

@[simp] theorem reduce_cls (A : Twist k) : reduce k (cls A) = complexClass A.underlying :=
  (relations k).descend_cls _ _ _ A

@[simp] theorem extendScalars_class (Z : Complexes k) :
    extendScalars k (complexClass Z) = cls Z.val :=
  (complexRelations k).descend_cls _ _ _ Z

theorem reduce_extend (k : Type u) [Field k] : LeftInverse (reduce k) (extendScalars k) := by
  have h : (reduce k).comp (extendScalars k) = AddMonoidHom.id _ := by
    apply (complexRelations k).hom_ext
    intro Z
    change reduce k (extendScalars k (complexClass Z)) = complexClass Z
    rw [extendScalars_class, reduce_cls, underlying_val]
  exact fun z ↦ DFunLike.congr_fun h z

variable (k) [CharZero k]

theorem extend_reduce (z : K₀ k) :
    extendScalars k (reduce k z) = fromUnit k (coefficient k z) := by
  have eq : (extendScalars k).comp ((reduce k).comp (inclusion k)) =
      (fromUnit k).comp (Flat.forget k) := by
    apply (Flat.relations k).hom_ext
    intro M
    change extendScalars k (reduce k (inclusion k (Flat.cls M))) =
      fromUnit k (Flat.forget k (Flat.cls M))
    rw [inclusion_cls, reduce_cls, extendScalars_class, Flat.forget_cls]
    change cls (stalk 0 (Flat.scalar k false M.V)) =
      inclusion k ((finrank k M.V : ℤ) • Flat.cls (Flat.line k false))
    rw [← inclusion_cls, Flat.scalar_cls]
  obtain ⟨v, rfl⟩ := inclusion_surjective k z
  rw [coefficient_on_inclusion]
  exact DFunLike.congr_fun eq v

/-- Euler characteristic identifies the ordinary coefficient group with ℤ. -/
def rankEquiv : ComplexK₀ k ≃+ ℤ :=
  ((coefficient k).comp (extendScalars k)).toAddEquiv ((reduce k).comp (fromUnit k))
    (by
      apply AddMonoidHom.ext
      intro z
      apply (reduce_extend k).injective
      change extendScalars k (reduce k (fromUnit k (coefficient k (extendScalars k z)))) =
        extendScalars k z
      rw [extend_reduce, (failures k).1, ← extend_reduce, reduce_extend k z])
    (by
      apply AddMonoidHom.ext
      intro n
      change coefficient k (extendScalars k (reduce k (fromUnit k n))) = n
      rw [extend_reduce, (failures k).1, (failures k).1])

theorem rank_class (Z : Complexes k) : rankEquiv k (complexClass Z) = Z.val.euler := by
  change coefficient k (extendScalars k (complexClass Z)) = _
  rw [extendScalars_class, coefficient_cls]

/-- Scalar extension on the triangle presentation. -/
def unit : ComplexK₀ k →+ TriangleK₀ k := (toTriangles k).comp (extendScalars k)

/-- Forget the positive-form components on the triangle presentation. -/
def augmentation : TriangleK₀ k →+ ComplexK₀ k := (reduce k).comp (fromTriangles k)

omit [CharZero k] in
theorem unit_class (Z : Complexes k) : unit k (complexClass Z) = triangleClass Z.val := by
  rw [unit, AddMonoidHom.comp_apply, extendScalars_class, toTriangles_cls]

theorem augmentation_class (A : Twist k) :
    augmentation k (triangleClass A) = complexClass A.underlying := by
  rw [augmentation, AddMonoidHom.comp_apply, fromTriangles_class, reduce_cls]

theorem unit_formula (z : ComplexK₀ k) :
    triangleCoords k (unit k z) = (rankEquiv k z, 0) := by
  have eq : extendScalars k z = fromUnit k (rankEquiv k z) := by
    have h := extend_reduce k (extendScalars k z)
    rw [reduce_extend k z] at h
    exact h
  change coordinates k ((triangleEquiv k).symm (triangleEquiv k (extendScalars k z))) = _
  rw [AddEquiv.symm_apply_apply, eq, unit_coords]

theorem augmentation_formula (z : TriangleK₀ k) :
    rankEquiv k (augmentation k z) = (triangleCoords k z).1 + (triangleCoords k z).2 := by
  change coefficient k (extendScalars k (reduce k (fromTriangles k z))) =
    (coordinates k (fromTriangles k z)).1 + (coordinates k (fromTriangles k z)).2
  rw [extend_reduce, (failures k).1, coefficient_coords]

theorem split_comparison : LeftInverse (augmentation k) (unit k) := by
  intro z
  apply (rankEquiv k).injective
  rw [augmentation_formula, unit_formula, add_zero]

theorem no_abstract_iso : ¬ Nonempty (ComplexK₀ k ≃+ TriangleK₀ k) := by
  rintro ⟨e⟩
  exact Flat.not_integer k ⟨((rankEquiv k).symm.trans e).trans (stalkEquiv k).symm⟩

theorem comparison_fails : ¬ Surjective (unit k) ∧ ¬ Injective (augmentation k) := by
  have h := split_comparison k
  constructor
  · exact fun e ↦ no_abstract_iso k ⟨AddEquiv.ofBijective (unit k) ⟨h.injective, e⟩⟩
  · exact fun e ↦ no_abstract_iso k ⟨(AddEquiv.ofBijective (augmentation k) ⟨e, h.surjective⟩).symm⟩

/-- The coefficient line in degree zero. -/
abbrev point (k : Type u) [Field k] : Complexes k :=
  ⟨stalk 0 (Flat.line k false), rfl, rfl⟩

omit [CharZero k] in
theorem regular_total : (point k).val.total = (Cubic.d : Module.End k (Forms k)) := by
  rw [← zero_connection]
  ext <;> simp [point, total, stalk, Flat.line, Flat.scalar, connection]

theorem coords_stalk (v : Flat.K₀ k) :
    triangleCoords k (stalkEquiv k v) = Flat.kZeroEquiv k v := by
  change coordinates k ((triangleEquiv k).symm (triangleEquiv k (inclusion k v))) = _
  rw [AddEquiv.symm_apply_apply, coordinates_inclusion]

theorem rank_point : rankEquiv k (complexClass (point k)) = 1 := by
  rw [rank_class]
  simp [point, euler, stalk, axis, Flat.line, Flat.scalar]
  exact (finrank_top k k).trans (finrank_self k)

/-- The obstruction is the virtual difference of the two actual stalks. -/
def obstruction : TriangleK₀ k :=
  triangleClass (stalk 0 (Flat.line k true)) - triangleClass (stalk 0 (Flat.line k false))

theorem obstruction_eq : obstruction k = stalkEquiv k (Flat.difference k) := by
  rw [Flat.difference, map_sub, stalkEquiv_cls, stalkEquiv_cls, obstruction]

theorem obstruction_ne_zero : obstruction k ≠ 0 := by
  rw [obstruction_eq]
  exact fun h ↦ Flat.difference_ne_zero k ((stalkEquiv k).injective (h.trans (map_zero _).symm))

theorem augmentation_kernel (z : TriangleK₀ k) :
    augmentation k z = 0 ↔ ∃ n : ℤ, z = n • obstruction k := by
  obtain ⟨v, rfl⟩ := (stalkEquiv k).surjective z
  rw [← (rankEquiv k).injective.eq_iff, map_zero, augmentation_formula, coords_stalk,
    ← Flat.forget_coords, Flat.kernel, obstruction_eq]
  exact exists_congr fun n ↦ by rw [← map_zsmul, (stalkEquiv k).injective.eq_iff]

end CohesiveK.Cubic.Twist
