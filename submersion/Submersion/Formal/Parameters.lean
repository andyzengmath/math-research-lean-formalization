module

public import Submersion.Formal.Flat
public import Submersion.Interval.Sections

/-!
# Smooth formal lifting on a fixed parameter set

The space of smooth coefficient functions is a real linear
subspace of all functions. Values outside the prescribed set
can be put to zero before solving the linear system.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries

variable {P σ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P}
  {s q : ℕ}

def smoothSpace (V : Set P) : Submodule ℝ (P → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f V}
  zero_mem' := show ContDiffOn ℝ ∞ (fun _ ↦ (0:ℝ)) V from contDiffOn_const
  add_mem' := fun {f _} a b ↦ (show ContDiffOn ℝ ∞ f V from a).add b
  smul_mem' := fun r {f} a ↦ (show ContDiffOn ℝ ∞ f V from a).const_smul r

def Regular (V : Set P) (B : P → MvPowerSeries σ ℝ) :=
  ∀ d : σ →₀ ℕ, ContDiffOn ℝ ∞ (fun y ↦ coeff d (B y)) V

theorem Regular.mono {B : P → MvPowerSeries σ ℝ} (h : Regular V B) {U} (sub : U ⊆ V) :
    Regular U B := fun d ↦ (h d).mono sub

theorem solve_on (V : Set P) (C : Fin q → Fin s → MvPowerSeries σ ℝ)
    (B : Fin q → P → MvPowerSeries σ ℝ) (reg : ∀ i, Regular V (B i))
    (values : ∀ x ∈ V, ∃ h : Fin s → MvPowerSeries σ ℝ, ∀ i, B i x = ∑ j, C i j * h j) :
    ∃ H : Fin s → P → MvPowerSeries σ ℝ, (∀ j, Regular V (H j)) ∧
      ∀ i, ∀ x ∈ V, B i x = ∑ j, C i j * H j x := by
  classical
  let D (i) := V.indicator (B i)
  have agree (i) (x) (hx : x ∈ V) : D i x = B i x := indicator_of_mem hx _
  have ok (i) : D i ∈ series σ (smoothSpace V) := by
    intro d
    change ContDiffOn ℝ ∞ (fun t ↦ coeff d (D i t)) V
    exact (reg i d).congr fun t ht ↦ congrArg (coeff d) (agree i t ht)
  have pt (x) : ∃ h : Fin s → MvPowerSeries σ ℝ, ∀ i, D i x = ∑ j, C i j * h j := by
    by_cases hx : x ∈ V
    · simpa only [fun i ↦ agree i x hx] using values x hx
    · exact ⟨fun _ ↦ 0, fun i ↦ by simp [D, hx]⟩
  obtain ⟨H, u, eq⟩ := solve (smoothSpace V) C D ok pt
  exact ⟨H, fun j d ↦ u j d, fun i x hx ↦ (agree i x hx).symm.trans (eq i x)⟩

def atParam (V : Set P) (y : V) :
    MvPowerSeries σ (Interval.Sections V) →+* MvPowerSeries σ ℝ :=
  MvPowerSeries.map (Interval.ev y)

theorem ambient_series (B : MvPowerSeries σ (Interval.Sections V)) :
    ∃ G : P → MvPowerSeries σ ℝ, Regular V G ∧ ∀ t : V, G t = atParam V t B := by
  choose f sf eq using fun d ↦ Interval.representative (coeff d B)
  refine ⟨fun x d ↦ f d x, sf, fun t ↦ ?_⟩
  apply MvPowerSeries.ext
  intro d
  rw [atParam, coeff_map, ← eq, Interval.ev_section]
  rfl

/-- Formal parameter lifting with a prescribed generating matrix on the original set V. -/
theorem parameter_lift (V : Set P) (C : Fin q → Fin s → MvPowerSeries σ ℝ)
    (B : Fin q → MvPowerSeries σ (Interval.Sections V))
    (values : ∀ x : V, ∃ h : Fin s → MvPowerSeries σ ℝ,
      ∀ i, atParam V x (B i) = ∑ j, C i j * h j) :
    ∃ H : Fin s → MvPowerSeries σ (Interval.Sections V),
      ∀ i, ∀ x : V, atParam V x (B i) = ∑ j, C i j * atParam V x (H j) := by
  choose f sf eq using fun i ↦ ambient_series (B i)
  have pt (x) (hx : x ∈ V) :
      ∃ h : Fin s → MvPowerSeries σ ℝ, ∀ i, f i x = ∑ j, C i j * h j := by
    obtain ⟨h, u⟩ := values ⟨x,hx⟩
    exact ⟨h, fun i ↦ (eq i ⟨x,hx⟩).trans (u i)⟩
  obtain ⟨H, sh, good⟩ := solve_on V C f sf pt
  let T (j) : MvPowerSeries σ (Interval.Sections V) :=
    fun d ↦ Interval.sectionOf V (fun t ↦ coeff d (H j t)) (sh j d)
  have e (x : V) (j) : atParam V x (T j) = H j x := by
    apply MvPowerSeries.ext
    intro d
    rfl
  refine ⟨T, fun i x ↦ ?_⟩
  rw [← eq i x]
  simp_rw [e]
  exact good i x x.property

end Submersion.Formal
