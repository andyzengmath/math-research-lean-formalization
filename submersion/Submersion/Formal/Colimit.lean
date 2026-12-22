module

public import Submersion.Formal.Levels

/-!
# The universal property for simultaneous restriction of every coefficient

The target is any commutative ring. Compatibility is required
only for restriction along inclusions of open neighborhoods of
the origin.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

variable {P σ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem common_level (a b : Uniform σ P) :
    ∃ V, IsOpen V ∧ ∃ h : V ∈ 𝓝 (0:P), ∃ F G : Level σ V,
      level σ h F = a ∧ level σ h G = b := by
  obtain ⟨V, v, h, F, rfl⟩ := from_level a
  obtain ⟨W, w, k, G, rfl⟩ := from_level b
  exact ⟨V ∩ W, v.inter w, inter_mem h k, _, _,
    level_restrict h _ inter_subset_left F, level_restrict k _ inter_subset_right G⟩

/-- The filtered colimit of the coefficient rings in the uniform formal quotient. -/
theorem uniform_colimit {R : Type*} [CommRing R]
    (φ : ∀ V : Set P, IsOpen V → V ∈ 𝓝 (0:P) → Level σ V →+* R)
    (compatible : ∀ (V U : Set P) (v : IsOpen V) (u : IsOpen U)
      (h : V ∈ 𝓝 (0:P)) (k : U ∈ 𝓝 (0:P)) (i : U ⊆ V) (F : Level σ V),
      φ U u k (restrict σ i F) = φ V v h F) :
    ∃! f : Uniform σ P →+* R, ∀ (V : Set P) (v : IsOpen V) (h : V ∈ 𝓝 (0:P)),
      f.comp (level σ h) = φ V v h := by
  choose V op m F e using fun x : Uniform σ P ↦ from_level x
  let g (x) := φ (V x) (op x) (m x) (F x)
  have at_level (W : Set P) (w : IsOpen W) (h : W ∈ 𝓝 (0:P)) (a : Level σ W) :
      g (level σ h a) = φ W w h a := by
    let x := level σ h a
    obtain ⟨U, k, u, i, j, eq⟩ := (level_eq_iff (m x) h (F x) a).mp (e x)
    change φ (V x) (op x) (m x) (F x) = _
    rw [← compatible _ U _ u _ k i, ← compatible W U w u h k j, eq]
  let f : Uniform σ P →+* R := {
    toFun := g
    map_one' := by simpa using at_level univ isOpen_univ univ_mem 1
    map_zero' := by simpa using at_level univ isOpen_univ univ_mem 0
    map_add' := by
      intro x y
      obtain ⟨U, u, h, a, b, rfl, rfl⟩ := common_level x y
      rw [← map_add, at_level U u h, map_add, at_level U u h, at_level U u h]
    map_mul' := by
      intro x y
      obtain ⟨U, u, h, a, b, rfl, rfl⟩ := common_level x y
      rw [← map_mul, at_level U u h, map_mul, at_level U u h, at_level U u h] }
  refine ⟨f, fun W w h ↦ RingHom.ext (at_level W w h), ?_⟩
  intro other agree
  apply RingHom.ext
  intro x
  change other x = φ (V x) (op x) (m x) (F x)
  rw [← agree, RingHom.comp_apply, e]

end Submersion.Formal
