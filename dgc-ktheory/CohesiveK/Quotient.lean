module

public import CohesiveK.Twist

/-!
# Strict quotients of bounded cubic twists

The grading projections, the sign and the three operators all descend through the
same quotient of the coefficient vector space.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {A B : Twist k}

/-- Descend an operator which preserves the image of an intertwiner. -/
def induced {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    (f : V →ₗ[k] W) (u : Module.End k V) (v : Module.End k W)
    (h : ∀ x, v (f x) = f (u x)) : Module.End k (W ⧸ f.range) :=
  f.range.mapQ f.range v <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨u x, (h x).symm⟩

@[simp] theorem induced_mk {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module k V] [Module k W] (f : V →ₗ[k] W) (u : Module.End k V) (v : Module.End k W)
    (h : ∀ x, v (f x) = f (u x)) (y : W) :
    induced f u v h (f.range.mkQ y) = f.range.mkQ (v y) := rfl

/-- The quotient inherits all the form components. -/
abbrev cokernel (f : A.V →ₗ[k] B.V) (h : Strict A B f) : Twist k where
  V := B.V ⧸ f.range
  piece i := (B.piece i).map f.range.mkQ
  support := B.support
  bounded i hi := by rw [B.bounded i hi, Submodule.map_bot]
  spans p hp := by
    have he := B.spans (p.comap f.range.mkQ) fun i v hv ↦ hp i ⟨v, hv, rfl⟩
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨v, rfl⟩ := f.range.mkQ_surjective y
    exact Submodule.eq_top_iff'.mp he v
  proj i := induced f (A.proj i) (B.proj i) (h.proj i)
  proj_on := by
    rintro i j _ ⟨v, hv, rfl⟩
    rw [induced_mk, B.proj_on i _ _ hv]
    split <;> simp
  sign := induced f A.sign B.sign h.sign
  sign_on := by
    rintro i _ ⟨v, hv, rfl⟩
    rw [induced_mk, B.sign_on _ _ hv, map_smul]
  δ := induced f A.δ B.δ h.δ
  X := induced f A.X B.X h.X
  Y := induced f A.Y B.Y h.Y
  δ_mem := by
    rintro i _ ⟨v, hv, rfl⟩
    exact ⟨_, B.δ_mem i v hv, rfl⟩
  X_mem := by
    rintro i _ ⟨v, hv, rfl⟩
    exact ⟨_, B.X_mem i v hv, rfl⟩
  Y_mem := by
    rintro i _ ⟨v, hv, rfl⟩
    exact ⟨_, B.Y_mem i v hv, rfl⟩
  δ_sq y := by
    obtain ⟨v, rfl⟩ := f.range.mkQ_surjective y
    rw [induced_mk, induced_mk, B.δ_sq, map_zero]
  horizontal y := by
    obtain ⟨v, rfl⟩ := f.range.mkQ_surjective y
    simp only [induced_mk, B.horizontal]
  curvature y := by
    obtain ⟨v, rfl⟩ := f.range.mkQ_surjective y
    simp only [induced_mk, ← map_add, ← map_sub, B.curvature]

theorem cokernel_exact {f : A.V →ₗ[k] B.V} (h : Strict A B f) (hi : Injective f) :
    ShortExact A B (cokernel f h) := by
  refine ⟨f, f.range.mkQ, h, ?_, hi, ?_, f.range.mkQ_surjective⟩
  · exact ⟨fun _ v hv ↦ ⟨v, hv, rfl⟩, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · exact LinearMap.exact_iff.mpr f.range.ker_mkQ

theorem ShortExact.dim {C : Twist k} (h : ShortExact A B C) :
    finrank k B.V = finrank k A.V + finrank k C.V := by
  obtain ⟨i, p, _, _, hi, he, hp⟩ := h
  exact dim_exact hi he hp

end CohesiveK.Cubic.Twist
