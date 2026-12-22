module

public import GlobalResolutions.BarSeries

@[expose] public section

/-!
# Smooth extension of bar sums across parameter corners

At a vertex the surviving coefficient extends by restricting a glued
zero-form. In positive dimensions we use the extension of the integrated
Taylor series. Products and finite sums use common open neighborhoods.
-/

open GlobalResolutions.Kernel.Twist
open Set
open scoped ContDiff

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

section Linear

variable [NormedAddCommGroup A] [NormedSpace ℝ A] {u v : E → A}

/-- A smooth ambient extension to one open neighborhood of the parameter set. -/
def Extends (P : Set E) (s : E → A) : Prop :=
  ∃ (U : Set E) (g : E → A), IsOpen U ∧ P ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧ EqOn s g P

theorem Extends.congr (hu : Extends P u) (he : EqOn u v P) : Extends P v := by
  obtain ⟨U, g, hU, hPU, hg, eg⟩ := hu
  exact ⟨U, g, hU, hPU, hg, he.symm.trans eg⟩

theorem extends_zero : Extends P (0 : E → A) :=
  ⟨univ, 0, isOpen_univ, subset_univ _, contDiffOn_const, fun _ _ => rfl⟩

theorem Extends.smul (hu : Extends P u) (c : ℝ) : Extends P (fun x => c • u x) := by
  obtain ⟨U, g, hU, hPU, hg, eg⟩ := hu
  exact ⟨U, fun x => c • g x, hU, hPU, contDiffOn_const.smul hg,
    fun _ hx => congrArg (c • ·) (eg hx)⟩

theorem Extends.add (hu : Extends P u) (hv : Extends P v) :
    Extends P (fun x => u x + v x) := by
  obtain ⟨U, g, hU, hPU, hg, eg⟩ := hu
  obtain ⟨V, h, hV, hPV, hh, eh⟩ := hv
  exact ⟨U ∩ V, fun x => g x + h x, hU.inter hV, subset_inter hPU hPV,
    (hg.mono inter_subset_left).add (hh.mono inter_subset_right),
    fun _ hx => congrArg₂ (· + ·) (eg hx) (eh hx)⟩

theorem extends_sum {I : Type*} (s : Finset I) (v : I → E → A)
    (h : ∀ i ∈ s, Extends P (v i)) : Extends P (fun x => ∑ i ∈ s, v i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact extends_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Evaluation of the zero-form at a fixed point of the closed simplex. -/
theorem SmoothForms.extends_zero_form [FiniteDimensional ℝ E] {p : ℕ} {f : Forms E A p}
    (hf : SmoothForms P f) {t : Times p} (ht : t ∈ ordered p) :
    Extends P (fun x => f 0 (x, t) ![]) := by
  obtain ⟨W, g, hW, hPW, hg, he⟩ := glue_extensions (hf 0)
  let φ := fun x : E => (x, t)
  have hφ : ContDiff ℝ ∞ φ := contDiff_id.prodMk contDiff_const
  refine ⟨φ ⁻¹' W, fun x => g (φ x) ![], hW.preimage hφ.continuous,
    fun _ hx => hPW ⟨hx, ht⟩, ?_, ?_⟩
  · exact (ContinuousAlternatingMap.apply ℝ (Times p) A
      (![] : Fin 0 → Times p)).contDiff.comp_contDiffOn
      (hg.comp (s := φ ⁻¹' W) hφ.contDiffOn fun _ h => h)
  · intro x hx
    exact congrArg (fun L => L ![]) (he (x := (x, t)) ⟨hx, ht⟩)

end Linear

variable [NormedRing A] [NormedAlgebra ℝ A]

theorem Extends.mul {u v : E → A} (hu : Extends P u) (hv : Extends P v) :
    Extends P (fun x => u x * v x) := by
  obtain ⟨U, g, hU, hPU, hg, eg⟩ := hu
  obtain ⟨V, h, hV, hPV, hh, eh⟩ := hv
  exact ⟨U ∩ V, fun x => g x * h x, hU.inter hV, subset_inter hPU hPV,
    (hg.mono inter_subset_left).mul (hh.mono inter_subset_right),
    fun _ hx => congrArg₂ (· * ·) (eg hx) (eh hx)⟩

/-- The original word sum extends smoothly across every parameter corner. -/
theorem extends_series [FiniteDimensional ℝ E] [CompleteSpace A] {p k : ℕ}
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (hf : ∀ i, SmoothForms P (f i)) :
    Extends P (series m f) := by
  cases p with
  | zero =>
    let g := fun i x => f i 0 (x, 0) ![]
    have h0 : (0 : Times 0) ∈ ordered 0 := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have hg (i) : Extends P (g i) := (hf i).extends_zero_form h0
    rcases k with _ | _ | k
    · exact (hg (.inl 0)).congr fun x _ => (hasSum_vertex_object m g x).tsum_eq.symm
    · exact (hg (.inr 0)).congr fun x _ => (hasSum_vertex_unary m g x).tsum_eq.symm
    · exact extends_zero.congr fun x _ => (hasSum_vertex_higher m g (by omega) x).tsum_eq.symm
  | succ p => exact extend_taylor m f (smooth_positive hf)

end GlobalResolutions.Kernel.Bar
