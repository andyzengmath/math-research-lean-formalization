module

public import Submersion.Interval.Germs

/-!
# Finite factorizations of a specified width

A presentation in the point-germ rings gives representatives
satisfying all base equations on one neighborhood and all joint
equations on another.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Compression

variable {R S : Type*} [CommRing R] [CommRing S] {q k : ℕ}

def Through (φ : R →+* S) (a : Fin q → R) (b : Fin q → S) (k : ℕ) : Prop :=
  ∃ (C : Fin q → Fin k → R) (H : Fin k → S),
    (∀ i, b i = ∑ j, φ (C i j) * H j) ∧ ∀ j, ∑ i, a i * C i j = 0

theorem factors_iff (φ : R →+* S) (a : Fin q → R) (b : Fin q → S) :
    Factors φ a b ↔ ∃ k, Through φ a b k := Iff.rfl

theorem Through.map {R' S' : Type*} [CommRing R'] [CommRing S']
    {φ : R →+* S} {ψ : R' →+* S'} {a : Fin q → R} {b : Fin q → S}
    (h : Through φ a b k) (f : R →+* R') (g : S →+* S')
    (comm : ∀ x, g (φ x) = ψ (f x)) : Through ψ (f ∘ a) (g ∘ b) k := by
  obtain ⟨C,H,e,r⟩ := h
  refine ⟨fun i j ↦ f (C i j), g ∘ H, fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa only [Function.comp_apply, map_sum, map_mul, comm] using congrArg g (e i)
  · simpa only [Function.comp_apply, map_sum, map_mul, map_zero] using congrArg f (r j)

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem local_equations {a : Fin q → Smooth E} {b : Fin q → Smooth (E × P)}
    (h : Through (pointProjection E P) (germ (𝓝 0) ∘ a) (germ (𝓝 0) ∘ b) k) :
    ∃ (C : Fin q → Fin k → Smooth E) (H : Fin k → Smooth (E × P)),
      (∀ᶠ x in 𝓝 (0:E), ∀ j, ∑ i, (a i).val x * (C i j).val x = 0) ∧
      ∀ᶠ z in 𝓝 (0:E × P), ∀ i, (b i).val z = ∑ j, (C i j).val z.1 * (H j).val z := by
  obtain ⟨c,g,e,r⟩ := h
  choose C hc using fun i j ↦ germ_surjective _ (c i j)
  choose H hg using fun j ↦ germ_surjective _ (g j)
  refine ⟨C, H, eventually_all.mpr (fun j ↦ ?_), eventually_all.mpr (fun i ↦ ?_)⟩
  · have rel : germ (𝓝 0) (∑ i, a i * C i j) = germ _ 0 := by
      simp only [map_sum, map_mul, hc, map_zero]
      exact r j
    filter_upwards [germ_eq.mp rel] with x hx
    rw [Interval.sum_apply] at hx
    exact hx
  · have comp (f : Smooth E) :
        germ (𝓝 (0:E × P)) (projection E P f) = pointProjection E P (germ _ f) := rfl
    have eq : germ (𝓝 0) (b i) = germ _ (∑ j, projection E P (C i j) * H j) := by
      simp only [map_sum, map_mul, comp, hc, hg]
      exact e i
    filter_upwards [germ_eq.mp eq] with z hz
    rw [Interval.sum_apply] at hz
    exact hz

end Submersion.Compression
