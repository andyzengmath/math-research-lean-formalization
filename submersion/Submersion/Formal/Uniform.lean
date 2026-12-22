module

public import Submersion.Formal.Parameters
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# The ring of formal series on a common fiber neighborhood

The germ is taken after forming the series. Equality therefore
uses one neighborhood for the entire infinite list of coefficients.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries

variable {P σ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V U : Set P}
  {f g : P → MvPowerSeries σ ℝ}

theorem regular_const (V : Set P) (a : MvPowerSeries σ ℝ) :
    Regular V (fun _ ↦ a) := fun _ ↦ contDiffOn_const

theorem Regular.add (a : Regular V f) (b : Regular V g) : Regular V (f+g) := by
  intro d
  simp only [Pi.add_apply, map_add]
  exact (a d).add (b d)

theorem Regular.neg (a : Regular V f) : Regular V (-f) := by
  intro d
  simp only [Pi.neg_apply, map_neg]
  exact (a d).neg

theorem Regular.mul (a : Regular V f) (b : Regular V g) : Regular V (f*g) := by
  classical
  intro d
  simp only [Pi.mul_apply, coeff_mul]
  exact ContDiffOn.sum fun p _ ↦ (a p.1).mul (b p.2)

def uniformRing (σ P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Subring (Germ (𝓝 (0:P)) (MvPowerSeries σ ℝ)) where
  carrier := {u | ∃ V ∈ 𝓝 (0:P), ∃ f : P → MvPowerSeries σ ℝ,
    Regular V f ∧ Germ.coeRingHom (𝓝 0) f = u}
  zero_mem' := ⟨univ, univ_mem, _, regular_const _ 0, rfl⟩
  one_mem' := ⟨univ, univ_mem, _, regular_const _ 1, rfl⟩
  neg_mem' := by
    rintro _ ⟨U, h, f, r, rfl⟩
    exact ⟨U, h, _, r.neg, map_neg _ _⟩
  add_mem' := by
    rintro _ _ ⟨U, h, f, r, rfl⟩ ⟨V, k, g, s, rfl⟩
    exact ⟨U ∩ V, inter_mem h k, _, (r.mono inter_subset_left).add
      (s.mono inter_subset_right), map_add _ _ _⟩
  mul_mem' := by
    rintro _ _ ⟨U, h, f, r, rfl⟩ ⟨V, k, g, s, rfl⟩
    exact ⟨U ∩ V, inter_mem h k, _, (r.mono inter_subset_left).mul
      (s.mono inter_subset_right), map_mul _ _ _⟩

abbrev Uniform (σ P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  ↥(uniformRing σ P)

def represent (h : V ∈ 𝓝 (0:P)) (r : Regular V f) : Uniform σ P :=
  ⟨Germ.coeRingHom (𝓝 0) f, V, h, f, r, rfl⟩

theorem represent_eq {h : U ∈ 𝓝 (0:P)} {k : V ∈ 𝓝 (0:P)}
    {r : Regular U f} {s : Regular V g} :
    represent h r = represent k s ↔ f =ᶠ[𝓝 0] g :=
  Subtype.ext_iff.trans Germ.coe_eq

def constant (σ P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    MvPowerSeries σ ℝ →+* Uniform σ P where
  toFun a := represent univ_mem (regular_const _ a)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def atOrigin (σ P : Type) [NormedAddCommGroup P] :
    Germ (𝓝 (0:P)) (MvPowerSeries σ ℝ) →+* MvPowerSeries σ ℝ where
  toFun g := g.liftOn (fun f ↦ f 0) (fun _ _ h ↦ h.eq_of_nhds)
  map_zero' := rfl
  map_one' := rfl
  map_add' u v := Germ.inductionOn₂ u v fun _ _ ↦ rfl
  map_mul' u v := Germ.inductionOn₂ u v fun _ _ ↦ rfl

def specialize (σ P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Uniform σ P →+* MvPowerSeries σ ℝ :=
  (atOrigin σ P).comp (uniformRing σ P).subtype

theorem specialize_constant :
    (specialize σ P).comp (constant σ P) = RingHom.id _ := rfl

theorem uniform_representatives {q : ℕ} (B : Fin q → Uniform σ P) :
    ∃ V ∈ 𝓝 (0:P), ∃ F : Fin q → P → MvPowerSeries σ ℝ, (∀ i, Regular V (F i)) ∧
      ∀ i, Germ.coeRingHom (𝓝 0) (F i) = (B i).val := by
  choose V h F r eq using fun i ↦ (B i).property
  exact ⟨⋂ i, V i, iInter_mem.mpr h, F, fun i ↦ (r i).mono (iInter_subset _ i), eq⟩

end Submersion.Formal
