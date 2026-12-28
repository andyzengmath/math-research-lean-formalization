module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Approximate colimits of normed rings

A ring homomorphism is called short if it does not increase norms. `ApproxColimit A f g` describes a
filtered system of normed rings `A i` and short ring homomorphisms, together with compatible short
maps `g i` to a normed ring `B`, such that

* the union of the images of the `A i` is dense in `B`;
* an element whose image in `B` has norm less than `ε` has norm less than `ε` at a later stage.

Filtered colimit cocones in the category of Banach rings have these properties
(`BanachRing.approxColimit_of_isColimit`). `K₀` is continuous along such systems of complete rings
(`BanachK.KZeroContinuity`).
-/

@[expose] public section

namespace BanachK

open CategoryTheory
open scoped NNReal

universe v w u

/-- A filtered system of normed rings and short maps, with short maps to `B` whose images together
are dense, such that a strict bound on the norm of an image in `B` holds at a later stage. The
structure does not require that `J` is filtered or that identity morphisms act as identities.
Results which need the former assume `[IsFiltered J]`, and no result needs the latter. -/
structure ApproxColimit {J : Type w} [Category.{v} J] (A : J → Type u) [∀ i, NormedRing (A i)]
    {B : Type*} [NormedRing B] (f : ∀ ⦃i j : J⦄, (i ⟶ j) → A i →+* A j) (g : ∀ i, A i →+* B) :
    Prop where
  /-- The transition maps preserve composition. -/
  map_map : ∀ ⦃i j k : J⦄ (φ : i ⟶ j) (ψ : j ⟶ k) (x : A i), f ψ (f φ x) = f (φ ≫ ψ) x
  /-- The maps to `B` are compatible with the transition maps. -/
  to_map : ∀ ⦃i j : J⦄ (φ : i ⟶ j) (x : A i), g j (f φ x) = g i x
  /-- The transition maps are short. -/
  norm_map_le : ∀ ⦃i j : J⦄ (φ : i ⟶ j) (x : A i), ‖f φ x‖ ≤ ‖x‖
  /-- The maps to `B` are short. -/
  norm_to_le : ∀ (i : J) (x : A i), ‖g i x‖ ≤ ‖x‖
  /-- The union of the images of the stages is dense. -/
  exists_near : ∀ (b : B) {ε : ℝ}, 0 < ε → ∃ (i : J) (x : A i), ‖g i x - b‖ < ε
  /-- A strict bound on the norm of an image in `B` holds at a later stage. -/
  exists_norm_lt : ∀ {i : J} (x : A i) {ε : ℝ}, ‖g i x‖ < ε → ∃ (j : J) (φ : i ⟶ j), ‖f φ x‖ < ε

namespace ApproxColimit

variable {J : Type w} [Category.{v} J] [IsFiltered J] {A : J → Type u} [∀ i, NormedRing (A i)]
  {B : Type*} [NormedRing B] {f : ∀ ⦃i j : J⦄, (i ⟶ j) → A i →+* A j} {g : ∀ i, A i →+* B}
  {ι : Type*} [Finite ι]

/-- Finitely many elements of `B` can be approximated at one stage after a given one. -/
theorem exists_near_family (h : ApproxColimit A f g) (i₀ : J) (b : ι → B) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : J) (_ : i₀ ⟶ i) (x : ι → A i), ∀ k, ‖g i (x k) - b k‖ < ε := by
  classical
  choose i x hx using fun k ↦ h.exists_near (b k) hε
  obtain ⟨j, hj⟩ := IsFiltered.sup_objs_exists (insert i₀ (Set.finite_range i).toFinset)
  have φ (k : ι) : i k ⟶ j := (hj (by simp)).some
  exact ⟨j, (hj (by simp)).some, fun k ↦ f (φ k) (x k), fun k ↦ by rw [h.to_map]; exact hx k⟩

/-- A nonempty open set of finite families in `B` contains the image of a family from one stage
after a given one. -/
theorem exists_mem_of_isOpen (h : ApproxColimit A f g) (i₀ : J) {U : Set (ι → B)} (hU : IsOpen U)
    (hne : U.Nonempty) : ∃ (i : J) (_ : i₀ ⟶ i) (x : ι → A i), (fun k ↦ g i (x k)) ∈ U := by
  cases nonempty_fintype ι
  obtain ⟨b, hb⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU b hb
  obtain ⟨i, φ, x, hx⟩ := h.exists_near_family i₀ b hε
  exact ⟨i, φ, x, hball ((dist_pi_lt_iff hε).2 fun k ↦ by rw [dist_eq_norm]; exact hx k)⟩

/-- Finitely many strict bounds on norms of images in `B` hold at one later stage. -/
theorem exists_norm_lt_family (h : ApproxColimit A f g) {i : J} (x : ι → A i) {ε : ι → ℝ}
    (hx : ∀ k, ‖g i (x k)‖ < ε k) : ∃ (j : J) (φ : i ⟶ j), ∀ k, ‖f φ (x k)‖ < ε k := by
  choose j φ hφ using fun k ↦ h.exists_norm_lt (x k) (hx k)
  obtain ⟨l, ψ, χ, hχ⟩ := IsFiltered.wideSpan φ
  refine ⟨l, ψ, fun k ↦ ?_⟩
  rw [← hχ k, ← h.map_map]
  exact (h.norm_map_le _ _).trans_lt (hφ k)

/-- Let `Φ` be a continuous and monotone function of finitely many norms. If its value for the
images in `B` of elements of one stage is less than `ε`, then so is its value for the images of
these elements at a later stage. -/
theorem exists_apply_nnNorm_lt (h : ApproxColimit A f g) {i : J} (x : ι → A i)
    {Φ : (ι → ℝ≥0) → ℝ≥0} (hc : Continuous Φ) (hm : Monotone Φ) {ε : ℝ}
    (hx : Φ (fun k ↦ ‖g i (x k)‖₊) < ε) :
    ∃ (j : J) (φ : i ⟶ j), Φ (fun k ↦ ‖f φ (x k)‖₊) < ε := by
  have hc' : Continuous fun δ : ℝ≥0 ↦ (Φ fun k ↦ ‖g i (x k)‖₊ + δ : ℝ) := by fun_prop
  obtain ⟨δ, hδ, hδ'⟩ :=
    ((hc'.tendsto 0).eventually_lt_const (u := ε) (by simpa using hx)).exists_gt
  obtain ⟨j, φ, hφ⟩ := h.exists_norm_lt_family x (ε := fun k ↦ ‖g i (x k)‖ + δ)
    fun k ↦ lt_add_of_pos_right _ hδ
  have hle : (fun k ↦ ‖f φ (x k)‖₊) ≤ fun k ↦ ‖g i (x k)‖₊ + δ :=
    fun k ↦ NNReal.coe_le_coe.1 (hφ k).le
  exact ⟨j, φ, (NNReal.coe_le_coe.2 (hm hle)).trans_lt hδ'⟩

end ApproxColimit

end BanachK
