module

public import CohesiveK.Inclusion
public import CohesiveK.NormalForm

import Mathlib.Tactic.Abel

/-!
# Invariance under homotopy equivalences

The constant part of a closed map is a chain map. It intertwines the grading signs.
The obstruction to intertwining the operators SX is a commutator involving its one-form
part. After composing with the inverse chain map this obstruction has trace zero.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open Function LinearMap Module

universe u

variable {k : Type u} [Field k] {A B : Twist k}

/-- A closed morphism of degree zero with no restriction on its higher components. -/
structure Closed (A B : Twist k) (F : Forms A.V →ₗ[k] Forms B.V) : Prop where
  degree : FormDegree A B 0 F
  linear : RightLinear F
  chain : ∀ v, B.total (F v) = F (A.total v)

/-- The difference from the identity is a boundary in the endomorphism complex. -/
def HomotopicId (A : Twist k) (F : Module.End k (Forms A.V)) : Prop :=
  ∃ H : Module.End k (Forms A.V), FormDegree A A (-1) H ∧ RightLinear H ∧
    ∀ v, F v = v + (A.total (H v) + H (A.total v))

/-- Isomorphism in the homotopy category, expressed on representatives. -/
def HomotopyEquiv (A B : Twist k) : Prop :=
  ∃ (F : Forms A.V →ₗ[k] Forms B.V) (G : Forms B.V →ₗ[k] Forms A.V),
    Closed A B F ∧ Closed B A G ∧ HomotopicId A (G.comp F) ∧ HomotopicId B (F.comp G)

theorem HomotopyEquiv.refl (A : Twist k) : HomotopyEquiv A A := by
  have closed : Closed A A LinearMap.id :=
    ⟨fun i v h ↦ by simpa using h, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have eq : HomotopicId A LinearMap.id := by
    refine ⟨0, fun _ _ _ ↦ ⟨zero_mem _, zero_mem _, zero_mem _⟩, ?_, ?_⟩
    · intro v a
      ext <;> simp [act]
    · intro v
      simp
  exact ⟨LinearMap.id, LinearMap.id, closed, closed, eq, eq⟩

variable {F : Forms A.V →ₗ[k] Forms B.V} {G : Forms B.V →ₗ[k] Forms A.V}

theorem Closed.coefficient_degree (h : Closed A B F) : Degree A B 0 (part₀ F) :=
  fun i v hv ↦ (h.degree i (v, 0, 0) ⟨hv, zero_mem _, zero_mem _⟩).1

theorem Closed.chain_map (h : Closed A B F) (v : A.V) :
    B.δ (part₀ F v) = part₀ F (A.δ v) :=
  (congrArg Prod.fst (h.chain (v, 0, 0))).trans (h.linear.first _)

theorem Closed.first_order (h : Closed A B F) (v : A.V) :
    B.sign (B.X (part₀ F v)) + B.δ (part₁ F v) =
      part₁ F (A.δ v) + part₀ F (A.sign (A.X v)) := by
  have e := (congrArg (fun u ↦ u.2.1) (h.chain (v, 0, 0))).trans (h.linear.second _)
  change _ = part₁ F (A.δ v) + part₀ F (A.sign (A.X v) + A.δ 0) at e
  rw [map_zero, add_zero] at e
  exact e

theorem HomotopicId.on_coefficients (h : HomotopicId A (G.comp F)) (hg : RightLinear G) :
    ∃ s : Module.End k A.V, ∀ v,
      part₀ G (part₀ F v) = v + (A.δ (s v) + s (A.δ v)) := by
  obtain ⟨H, _, lin, hom⟩ := h
  refine ⟨part₀ H, fun v ↦ ?_⟩
  have e := congrArg Prod.fst (hom (v, 0, 0))
  change (G (F (v, 0, 0))).1 = v + (A.δ (part₀ H v) + (H (A.total (v, 0, 0))).1) at e
  rw [hg.first, lin.first] at e
  exact e

section Trace

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

/-- The trace kills an additive commutator. -/
theorem trace_mod_commutator (a b u v : Module.End k V)
    (h : ∀ x, a x + u (v x) = b x + v (u x)) : trace k V a = trace k V b := by
  have e : a + u.comp v = b + v.comp u := LinearMap.ext h
  have eq := congrArg (trace k V) e
  rw [map_add, map_add, trace_comp_comm' v u] at eq
  exact add_right_cancel eq

theorem trace_homotopic (a d t s : Module.End k V) (ha : ∀ x, a (d x) = -d (a x))
    (ht : ∀ x, t x = x + (d (s x) + s (d x))) : trace k V (a.comp t) = trace k V a := by
  apply trace_mod_commutator _ _ d (a.comp s)
  intro x
  simp only [LinearMap.comp_apply, ht, map_add, ha]
  abel

/-- Transfer a trace across two chain maps inverse up to homotopy. -/
theorem trace_transfer (a d : Module.End k V) (b d₂ : Module.End k W)
    (f : V →ₗ[k] W) (g : W →ₗ[k] V) (z : V →ₗ[k] W)
    (ha : ∀ x, a (d x) = -d (a x)) (hb : ∀ y, b (d₂ y) = -d₂ (b y))
    (hg : ∀ y, d (g y) = g (d₂ y))
    (h : ∀ x, b (f x) + d₂ (z x) = z (d x) + f (a x))
    (h₁ : ∃ s : Module.End k V, ∀ x, g (f x) = x + (d (s x) + s (d x)))
    (h₂ : ∃ s : Module.End k W, ∀ y, f (g y) = y + (d₂ (s y) + s (d₂ y))) :
    trace k V a = trace k W b := by
  obtain ⟨r, hr⟩ := h₁
  obtain ⟨s, hs⟩ := h₂
  calc
    _ = trace k V ((a.comp g).comp f) := (trace_homotopic a d (g.comp f) r ha hr).symm
    _ = trace k W (f.comp (a.comp g)) := trace_comp_comm' _ _
    _ = trace k W (b.comp (f.comp g)) := by
      apply trace_mod_commutator _ _ (z.comp g) d₂
      intro y
      simpa only [LinearMap.comp_apply, hg, add_comm] using (h (g y)).symm
    _ = trace k W b := trace_homotopic b d₂ _ s hb hs

end Trace

theorem HomotopyEquiv.character_eq (h : HomotopyEquiv A B) : A.character = B.character := by
  obtain ⟨F, G, hf, hg, h₁, h₂⟩ := h
  have e₁ := h₁.on_coefficients hg.linear
  have e₂ := h₂.on_coefficients hf.linear
  apply Prod.ext
  · refine trace_transfer A.sign A.δ B.sign B.δ (part₀ F) (part₀ G) 0
      A.sign_δ B.sign_δ hg.chain_map ?_ e₁ e₂
    intro v
    simp [hf.coefficient_degree.sign]
  · refine trace_transfer (A.sign.comp A.X) A.δ (B.sign.comp B.X) B.δ (part₀ F) (part₀ G)
      (part₁ F) ?_ ?_ hg.chain_map hf.first_order e₁ e₂
    · intro v
      rw [LinearMap.comp_apply, ← A.horizontal, A.sign_δ]
      rfl
    · intro v
      rw [LinearMap.comp_apply, ← B.horizontal, B.sign_δ]
      rfl

/-- The computed group identifies any two homotopy-equivalent twists. -/
theorem HomotopyEquiv.cls_eq [CharZero k] (h : HomotopyEquiv A B) : cls A = cls B := by
  have e := h.character_eq
  rw [integral_character, integral_character] at e
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
  have last := Int.cast_injective (α := k) h₂
  have total := Int.cast_injective (α := k) h₁
  rw [last] at total
  exact (coordinates k).injective (Prod.ext (add_right_cancel total) last)

end CohesiveK.Cubic.Twist
