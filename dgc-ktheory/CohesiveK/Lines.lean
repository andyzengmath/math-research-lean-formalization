module

public import CohesiveK.Cubic
public import Mathlib.LinearAlgebra.Isomorphisms

import Mathlib.Tactic.Ring

/-!
# The line complexes in Example 5.3

The regular right module and each line have the same graded carrier. Computing the signed
commutator on all three coordinates gives the two scalar maps. We take actual quotients
of cycles by boundaries, and identify the resulting isomorphisms by their projections.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic

variable {k : Type*} [Field k]

/-- The differential on the line with connection a x. -/
def lineD (a : k) := connection (a • (1 : Module.End k k))

/-- Value at 1 determines a right-linear map, with no Koszul sign on right multiplication. -/
theorem right_linear (f : Forms k → Forms k) :
    (∀ r s, f (mul r s) = mul (f r) s) ↔ f = mul (f (unit k)) := by
  constructor
  · intro h
    funext s
    simpa using h (unit k) s
  · intro h r s
    rw [congrFun h (mul r s), congrFun h r, mul_assoc]

/-- Differential on the three coordinates of a morphism from the line a to the line b. -/
def homD (a b : k) : Module.End k (Forms k) where
  toFun u := (0, (b - a) * u.1, (a + b - 1) * u.2.1)
  map_add' u v := by simp [_root_.mul_add]
  map_smul' c u := by ext <;> simp <;> ring

/-- This calculation recovers the full differential from Block's commutator. -/
theorem commutator (a b : k) (u v : Forms k) :
    lineD b (mul u v) - mul (parity u) (lineD a v) = mul (homD a b u) v := by
  ext <;> simp [lineD, connection, mul, act, parity, homD] <;> ring

theorem homD_sq {a b : k} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b) :
    homD a b * homD a b = 0 := by
  have h : (a + b - 1) * (b - a) = 0 := by
    calc
      _ = b * b - b - (a * a - a) := by ring
      _ = 0 := by rw [ha.eq, hb.eq, sub_self, sub_self, sub_zero]
  apply LinearMap.ext
  intro u
  ext <;> simp [homD, ← _root_.mul_assoc, h]

/-- Cohomology of a square-zero total operator. The comap views the image inside the kernel. -/
abbrev Cohomology {V : Type*} [AddCommGroup V] [Module k V]
    (D : Module.End k V) (_ : D * D = 0) :=
  D.ker ⧸ D.range.comap D.ker.subtype

/-- A surjective coordinate on cycles, with kernel the boundaries, computes cohomology. -/
def projectCohomology {V : Type*} [AddCommGroup V] [Module k V]
    (D : Module.End k V) (h : D * D = 0) (p : V →ₗ[k] k)
    (onto : ∀ c, ∃ v, D v = 0 ∧ p v = c)
    (exactness : ∀ v, D v = 0 → (p v = 0 ↔ ∃ u, D u = v)) :
    Cohomology D h ≃ₗ[k] k := by
  let f := p.comp D.ker.subtype
  have eq : D.range.comap D.ker.subtype = f.ker := by
    ext v
    exact (exactness v.val v.property).symm
  have surj : Function.Surjective f := by
    intro c
    obtain ⟨v, hv, hc⟩ := onto c
    exact ⟨⟨v, hv⟩, hc⟩
  exact (Submodule.quotEquivOfEq _ _ eq).trans (f.quotKerEquivOfSurjective surj)

/-- For equal labels only the degree-zero class survives. -/
def sameLine {a : k} (ha : IsIdempotentElem a) :
    Cohomology (homD a a) (homD_sq ha ha) ≃ₗ[k] k := by
  have hn : a + a - 1 ≠ 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp ha with rfl | rfl <;> simp
  refine projectCohomology _ _ (LinearMap.fst k k (k × k)) ?_ ?_
  · exact fun c ↦ ⟨(c, 0, 0), by ext <;> simp [homD], rfl⟩
  · intro v hv
    have h₁ := (mul_eq_zero.mp (show (a + a - 1) * v.2.1 = 0 from
      congrArg (fun z ↦ z.2.2) hv)).resolve_left hn
    change v.1 = 0 ↔ _
    constructor
    · intro h₀
      refine ⟨(0, v.2.2 / (a + a - 1), 0), ?_⟩
      ext <;> simp [homD, h₀, h₁, mul_div_cancel₀ _ hn]
    · rintro ⟨u, rfl⟩
      rfl

@[simp] theorem sameLine_mk {a : k} (ha : IsIdempotentElem a) (v : (homD a a).ker) :
    sameLine ha (Submodule.Quotient.mk v) = v.val.1 := rfl

/-- For distinct labels the surviving class is in degree two. -/
def differentLines {a b : k} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hne : a ≠ b) : Cohomology (homD a b) (homD_sq ha hb) ≃ₗ[k] k := by
  have hd : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hs : a + b - 1 = 0 := by
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp ha with rfl | rfl <;>
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp hb with rfl | rfl <;> simp_all
  refine projectCohomology _ _ ((LinearMap.snd k k k).comp (LinearMap.snd k k (k × k))) ?_ ?_
  · exact fun c ↦ ⟨(0, 0, c), by ext <;> simp [homD], rfl⟩
  · intro v hv
    have h₀ := (mul_eq_zero.mp (show (b - a) * v.1 = 0 from
      congrArg (fun z ↦ z.2.1) hv)).resolve_left hd
    change v.2.2 = 0 ↔ _
    constructor
    · intro h₂
      refine ⟨(v.2.1 / (b - a), 0, 0), ?_⟩
      ext <;> simp [homD, h₀, h₂, mul_div_cancel₀ _ hd]
    · rintro ⟨u, rfl⟩
      simp [homD, hs]

@[simp] theorem differentLines_mk {a b : k} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hne : a ≠ b) (v : (homD a b).ker) :
    differentLines ha hb hne (Submodule.Quotient.mk v) = v.val.2.2 := rfl

theorem square_zero : (d : Module.End k (Forms k)) * d = 0 := LinearMap.ext d_sq

/-- The augmentation a ↦ a₀ is an isomorphism on cohomology. -/
def augmentationEquiv (k : Type*) [Field k] : Cohomology (d (k := k)) square_zero ≃ₗ[k] k := by
  refine projectCohomology _ _ (LinearMap.fst k k (k × k)) ?_ ?_
  · exact fun c ↦ ⟨(c, 0, 0), by ext <;> simp [d], rfl⟩
  · intro v hv
    change v.1 = 0 ↔ _
    constructor
    · intro h₀
      refine ⟨contract v, ?_⟩
      simpa [hv, h₀] using contraction v
    · rintro ⟨u, rfl⟩
      rfl

@[simp] theorem augmentationEquiv_mk (v : (d (k := k)).ker) :
    augmentationEquiv k (Submodule.Quotient.mk v) = v.val.1 := rfl

end CohesiveK.Cubic
