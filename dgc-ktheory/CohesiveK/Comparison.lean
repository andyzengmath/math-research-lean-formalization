module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul

/-!
# Comparison on a basis of simple classes

This is the group-theoretic part of Theorem II and Corollary 5.1. The index type can be
infinite. For the application to topological K-theory the basis is supplied by dévissage.
-/

@[expose] public section

noncomputable section

namespace CohesiveK

open Function Finsupp

variable {I : Type*}

/-- Inclusion of the class of the trivial connection. -/
def unitMap (t : I) : ℤ →+ (I →₀ ℤ) := singleAddHom t

/-- Forgetting the connection weights each basis vector by its dimension. -/
def dimensionMap (d : I → ℕ) : (I →₀ ℤ) →+ ℤ :=
  liftAddHom fun i ↦ AddMonoidHom.mulRight (d i : ℤ)

@[simp] theorem dimensionMap_single (d : I → ℕ) (i : I) (n : ℤ) :
    dimensionMap d (single i n) = n * (d i : ℤ) := by
  simp [dimensionMap]

theorem dimensionMap_leftInverse (t : I) (d : I → ℕ) (ht : d t = 1) :
    LeftInverse (dimensionMap d) (unitMap t) := by
  intro n
  simp [unitMap, ht]

/-- Any other simple gives an explicit obstruction to both comparison maps. -/
theorem extra_simple {t i : I} (d : I → ℕ) (ht : d t = 1) (hi : i ≠ t) :
    single i 1 ∉ Set.range (unitMap t) ∧
      single i 1 - unitMap t (d i) ≠ 0 ∧
      dimensionMap d (single i 1 - unitMap t (d i)) = 0 := by
  have outside : single i 1 ∉ Set.range (unitMap t) := by
    rintro ⟨n, hn⟩
    have := DFunLike.congr_fun hn i
    simp [unitMap, single_eq_of_ne hi] at this
  refine ⟨outside, sub_ne_zero.mpr (fun h ↦ outside ⟨_, h.symm⟩), ?_⟩
  simp [dimensionMap_leftInverse t d ht (d i)]

/-- Corollary 5.1 on the direct sum. Both tests detect exactly a singleton set of simples. -/
theorem comparison_criterion (t : I) (d : I → ℕ) (ht : d t = 1) :
    (Bijective (unitMap t) ↔ Subsingleton I) ∧
    (Bijective (dimensionMap d) ↔ Subsingleton I) := by
  have left := dimensionMap_leftInverse t d ht
  have right (h : Subsingleton I) : LeftInverse (unitMap t) (dimensionMap d) := by
    have comp : (unitMap t).comp (dimensionMap d) = AddMonoidHom.id (I →₀ ℤ) := by
      apply Finsupp.addHom_ext
      intro i n
      rw [h.elim i t]
      simp [ht, unitMap]
    exact fun v ↦ DFunLike.congr_fun comp v
  constructor
  · refine ⟨fun h ↦ ?_, fun h ↦ ⟨left.injective, (right h).surjective⟩⟩
    apply (subsingleton_iff_forall_eq t).mpr
    intro i
    by_contra hi
    exact (extra_simple d ht hi).1 (h.2 _)
  · refine ⟨fun h ↦ ?_, fun h ↦ ⟨(right h).injective, left.surjective⟩⟩
    apply (subsingleton_iff_forall_eq t).mpr
    intro i
    by_contra hi
    obtain ⟨_, hn, hz⟩ := extra_simple d ht hi
    exact hn (h.1 (hz.trans (map_zero _).symm))

/-- The last step of Theorem II. A surjection from the heart followed by a map
to a group with the same simple basis is invertible at both steps. -/
theorem comparison_of_simple_basis {H T K : Type*}
    [AddCommGroup H] [AddCommGroup T] [AddCommGroup K]
    (heart : (I →₀ ℤ) ≃+ H) (target : (I →₀ ℤ) ≃+ K)
    (a : H →+ T) (b : T →+ K) (generated : Surjective a)
    (compat : ∀ i, b (a (heart (single i 1))) = target (single i 1)) :
    Bijective a ∧ Bijective b := by
  have comm : (b.comp (a.comp heart.toAddMonoidHom)) = target.toAddMonoidHom := by
    apply Finsupp.addHom_ext
    intro i n
    have h : single i n = n • (single i 1 : I →₀ ℤ) := by simp
    rw [h, map_zsmul, map_zsmul]
    exact congrArg (n • ·) (compat i)
  have composite : Bijective (b ∘ a) := by
    rw [← Bijective.of_comp_iff _ heart.bijective]
    change Bijective (b.comp (a.comp heart.toAddMonoidHom))
    rw [comm]
    exact target.bijective
  have ha : Bijective a := ⟨fun _ _ h ↦ composite.1 (congrArg b h), generated⟩
  exact ⟨ha, (Bijective.of_comp_iff b ha).mp composite⟩

end CohesiveK
