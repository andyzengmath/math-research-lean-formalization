module

public import CohesiveK.CohomologyConnection
public import CohesiveK.TotalGrading

/-!
# Scalar extension and the coefficient functor

Both maps are induced by operations on complexes. Extension from k gives
zero positive coefficients. Reduction retains the bounded coefficient complex.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap
open CohesiveK.Cubic.Twist (Complexes ComplexK₀ complexClass complexRelations point rankEquiv
  rank_class)

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} (A : Positive k ι J)

/-- Extend a complex over the field by the canonical signed differential. -/
abbrev bare (C : Complexes k) : Bounded A where
  C := C
  θ := 0
  degree := by intros; simp
  flat := by intro x; simp

theorem bare_exact {X Y Z : Complexes k} (h : Cubic.Twist.ShortExact X.val Y.val Z.val) :
    ShortExact (bare A X) (bare A Y) (bare A Z) := by
  obtain ⟨i, p, hi, hp, inj, he, surj⟩ := h
  exact ⟨i, p, ⟨hi, fun _ ↦ (map_zero _).symm⟩,
    ⟨hp, fun _ ↦ (map_zero _).symm⟩, inj, he, surj⟩

/-- Extension along k → A. -/
def extend : ComplexK₀ k →+ K₀ A :=
  (complexRelations k).descend (fun C ↦ cls (bare A C))
    (fun _ _ _ h ↦ (bare_exact A h).add) (fun C h ↦ (bare A C).vanish h)

/-- Projection along A → k. -/
def reduce : K₀ A →+ ComplexK₀ k :=
  (relations A).descend (fun E ↦ complexClass E.C) (by
    rintro E F G ⟨i, p, hi, hp, inj, he, surj⟩
    exact (complexRelations k).additivity ⟨i, p, hi.chain, hp.chain, inj, he, surj⟩)
    (fun _ h ↦ (complexRelations k).vanish h)

@[simp] theorem extend_cls (C : Complexes k) :
    extend A (complexClass C) = cls (bare A C) := (complexRelations k).descend_cls _ _ _ _

@[simp] theorem reduce_cls (E : Bounded A) :
    reduce A (cls E) = complexClass E.C := (relations A).descend_cls _ _ _ _

theorem split : LeftInverse (reduce A) (extend A) := by
  have h : (reduce A).comp (extend A) = AddMonoidHom.id _ := by
    apply (complexRelations k).hom_ext
    intro C
    change reduce A (extend A (complexClass C)) = complexClass C
    rw [extend_cls, reduce_cls]
  exact fun x ↦ DFunLike.congr_fun h x

variable [Fintype ι]

/-- The trivial connection in the one-form basis. -/
abbrev trivialRep : A.Heart :=
  Point.toRep (Pi.basisFun k ι) (Point.trivialLine A.d₁ A.μ₁)

theorem trivial_simple : (trivialRep A).Simple :=
  Point.trivial_simple (Pi.basisFun k ι) A.d₁ A.μ₁

theorem bare_line : bare A (point k) = stalk 0 (trivialRep A) := by
  have hz : (trivialRep A).X = 0 := by
    funext i
    apply LinearMap.ext
    intro x
    change Point.pair k ((Pi.basisFun k ι).coord i) 0 = 0
    exact map_zero _
  have h : linearPart A (stalkComplex (k := k) 0 k).val (trivialRep A).X = 0 := by
    rw [hz]
    apply LinearMap.ext
    intro x
    rw [linearPart_apply]
    simp
  unfold bare stalk
  simp only [h]

theorem stalk_euler (M : A.Heart) :
    (stalk 0 M).M.euler = (finrank k M.V : ℤ) := by
  change (Cubic.Twist.stalk 0 (Cubic.Flat.scalar k false M.V)).euler = _
  simp [Cubic.Twist.euler, Cubic.Twist.stalk, Cubic.Twist.axis, Cubic.Flat.scalar]
  exact finrank_top _ _

variable [CharZero k]

theorem extend_formula (z : ComplexK₀ k) :
    coordinates A (extend A z) = unitMap (Rep.label (trivial_simple A)) (rankEquiv k z) := by
  have line : rankEquiv k (complexClass (point k)) = 1 := by
    rw [rank_class]
    change (stalk 0 (trivialRep A)).M.euler = _
    rw [stalk_euler]
    exact_mod_cast finrank_self k
  have e : z = rankEquiv k z • complexClass (point k) := by
    apply (rankEquiv k).injective
    rw [map_zsmul, line, Int.zsmul_eq_mul, mul_one]
  conv_lhs => rw [e]
  rw [map_zsmul, map_zsmul, extend_cls, bare_line, coordinates_stalk _ (trivial_simple A)]
  simp [unitMap]

theorem reduce_formula (z : K₀ A) :
    rankEquiv k (reduce A z) = dimensionMap Rep.weight (coordinates A z) := by
  have h : (rankEquiv k).toAddMonoidHom.comp ((reduce A).comp (inclusion A)) =
      Rep.forget A.equations := by
    apply (Rep.relations A.equations).hom_ext
    intro M
    change rankEquiv k (reduce A (inclusion A (Rep.cls M))) = Rep.forget _ (Rep.cls M)
    rw [inclusion_cls, reduce_cls, rank_class, Rep.forget_cls]
    exact stalk_euler A M
  obtain ⟨u, rfl⟩ := (stalkEquiv A).surjective z
  rw [coordinates, AddEquiv.trans_apply, AddEquiv.symm_apply_apply, ← Rep.forget_formula]
  exact DFunLike.congr_fun h u

/-- The exact-group criterion after passing to all bounded coefficients. -/
theorem criterion :
    (Bijective (extend A) ↔ ∀ M : Point.Connection A.d₁ A.μ₁, Point.Filtered A.d₁ A.μ₁ M) ∧
    (Bijective (reduce A) ↔ ∀ M : Point.Connection A.d₁ A.μ₁, Point.Filtered A.d₁ A.μ₁ M) := by
  let t := Rep.label (trivial_simple A)
  have hw : Rep.weight t = 1 := finrank_self k
  have h := comparison_criterion t Rep.weight hw
  have u : coordinates A ∘ extend A = unitMap t ∘ rankEquiv k := funext (extend_formula A)
  have q : rankEquiv k ∘ reduce A = dimensionMap Rep.weight ∘ coordinates A :=
    funext (reduce_formula A)
  rw [Point.filtration_iff (Pi.basisFun k ι),
    ← (coordinates A).bijective.of_comp_iff' (extend A),
    ← (rankEquiv k).bijective.of_comp_iff' (reduce A), u, q]
  exact ⟨(Bijective.of_comp_iff _ (rankEquiv k).bijective).trans h.1,
    (Bijective.of_comp_iff _ (coordinates A).bijective).trans h.2⟩

end CohesiveK.Bounded
