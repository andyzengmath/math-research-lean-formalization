module

public import Submersion.Formal.Uniform

/-!
# Formal series on an open neighborhood and restriction

Every uniform germ comes from one level. Two representatives
give the same germ exactly when their full formal series agree
after restriction to a common smaller open neighborhood.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries

variable {P σ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V W U : Set P}

def restrictSmooth (h : U ⊆ V) : Interval.Sections V →+* Interval.Sections U where
  toFun u := ⟨fun x ↦ u.val ⟨x, h x.property⟩, by
    obtain ⟨f, s, rfl⟩ := Interval.representative u
    exact ⟨f, s.mono h, rfl⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

abbrev Level (σ : Type) (V : Set P) := MvPowerSeries σ (Interval.Sections V)

def restrict (σ : Type) (h : U ⊆ V) : Level σ V →+* Level σ U :=
  MvPowerSeries.map (restrictSmooth h)

theorem at_restrict (h : U ⊆ V) (F : Level σ V) (x : U) :
    atParam U x (restrict σ h F) = atParam V ⟨x, h x.property⟩ F := rfl

theorem level_ext {F G : Level σ V} (eq : ∀ x : V, atParam V x F = atParam V x G) :
    F = G := by
  apply MvPowerSeries.ext
  intro m
  apply Interval.section_ext
  intro x
  exact congrArg (coeff m) (eq x)

def ambient (F : Level σ V) : P → MvPowerSeries σ ℝ := (ambient_series F).choose

theorem ambient_eq (F : Level σ V) {x : P} (h : x ∈ V) :
    ambient F x = atParam V ⟨x,h⟩ F :=
  (ambient_series F).choose_spec.2 ⟨x,h⟩

def level (σ : Type) (h : V ∈ 𝓝 (0:P)) : Level σ V →+* Uniform σ P where
  toFun F := represent h (show Regular V (ambient F) from (ambient_series F).choose_spec.1)
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [h] with x hx
    exact (ambient_eq _ hx).trans (map_zero _)
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [h] with x hx
    exact (ambient_eq _ hx).trans (map_one _)
  map_add' F G := by
    apply Subtype.ext
    change Germ.coeRingHom _ (ambient (F+G)) = Germ.coeRingHom _ (ambient F + ambient G)
    apply Germ.coe_eq.mpr
    filter_upwards [h] with x hx
    rw [Pi.add_apply, ambient_eq _ hx, ambient_eq _ hx, ambient_eq _ hx, map_add]
  map_mul' F G := by
    apply Subtype.ext
    change Germ.coeRingHom _ (ambient (F*G)) = Germ.coeRingHom _ (ambient F * ambient G)
    apply Germ.coe_eq.mpr
    filter_upwards [h] with x hx
    rw [Pi.mul_apply, ambient_eq _ hx, ambient_eq _ hx, ambient_eq _ hx, map_mul]

theorem level_restrict (v : V ∈ 𝓝 (0:P)) (u : U ∈ 𝓝 (0:P)) (h : U ⊆ V) (F : Level σ V) :
    level σ u (restrict σ h F) = level σ v F := by
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [u] with x hx
  rw [ambient_eq _ hx, ambient_eq _ (h hx), at_restrict]

theorem level_eq_iff (v : V ∈ 𝓝 (0:P)) (w : W ∈ 𝓝 (0:P)) (F : Level σ V) (G : Level σ W) :
    level σ v F = level σ w G ↔ ∃ U ∈ 𝓝 (0:P), IsOpen U ∧
      ∃ (h : U ⊆ V) (k : U ⊆ W), restrict σ h F = restrict σ k G := by
  constructor
  · intro eq
    have e : ambient F =ᶠ[𝓝 0] ambient G := Germ.coe_eq.mp (congrArg Subtype.val eq)
    obtain ⟨U, sub, op, z⟩ := mem_nhds_iff.mp (inter_mem (inter_mem v w) e)
    have l : U ⊆ V := fun _ m ↦ (sub m).1.1
    have r : U ⊆ W := fun _ m ↦ (sub m).1.2
    refine ⟨U, op.mem_nhds z, op, l, r, level_ext ?_⟩
    rintro ⟨x,hx⟩
    rw [at_restrict, at_restrict, ← ambient_eq, ← ambient_eq]
    exact (sub hx).2
  · rintro ⟨U, u, _, h, k, e⟩
    rw [← level_restrict v u h F, ← level_restrict w u k G, e]

theorem from_level (u : Uniform σ P) :
    ∃ V, IsOpen V ∧ ∃ h : V ∈ 𝓝 (0:P), ∃ F : Level σ V, level σ h F = u := by
  obtain ⟨U, m, f, reg, eq⟩ := u.property
  obtain ⟨V, sub, op, p⟩ := mem_nhds_iff.mp m
  let F : Level σ V := fun i ↦ Interval.sectionOf V _ (reg.mono sub i)
  refine ⟨V, op, op.mem_nhds p, F, Subtype.ext (Eq.trans ?_ eq)⟩
  apply Germ.coe_eq.mpr
  filter_upwards [op.mem_nhds p] with x hx
  rw [ambient_eq _ hx]
  rfl

end Submersion.Formal
