module

public import Submersion.Division.Parameterized
public import Submersion.Interval.Compact
public import Submersion.Smooth

/-!
# Positive damping on a bounded open set

First obtain a single weight for all components. Multiplication by
a smooth function flat on the complement then kills every boundary
jet of both the weight and the product.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Compression

open Division

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The zero extension is expressed by a scalar which vanishes off the domain. -/
theorem positive_damping {U : Set E} (op : IsOpen U) (compact : IsCompact (closure U))
    {f : E → V} (h : ContDiffOn ℝ ∞ f U) :
    ∃ s : Smooth E, HasCompactSupport s.val ∧ (∀ x ∈ U, 0 < s.val x) ∧
      FlatAlong Uᶜ s.val ∧ ContDiff ℝ ∞ (fun x ↦ s.val x • f x) ∧
      FlatAlong Uᶜ (fun x ↦ s.val x • f x) := by
  obtain ⟨w, sw, sf, pos, _⟩ := Interval.compact_damp op compact h
  have flat : FlatAlong (Division.over ℝ Uᶜ) (fun _ ↦ (0 : ℝ)) :=
    fun _ _ ↦ flat_of_local EventuallyEq.rfl
  obtain ⟨r, sr, fr, _, pr, _⟩ := base_divisor op.isClosed_compl contDiff_const flat
  let s : Smooth E := ⟨fun x ↦ r x * w x, sr.mul sw⟩
  have z : FlatAlong Uᶜ s.val := fr.smul sr sw
  have prod : (fun x ↦ s.val x • f x) = fun x ↦ r x • w x • f x :=
    funext fun x ↦ mul_smul _ _ _
  refine ⟨s, ?_, fun x hx ↦ mul_pos (pr x (notMem_compl_iff.mpr hx)) (pos x hx), z, ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact compact (fun x hx ↦ subset_closure ?_)
    by_contra bad
    exact hx (z.zero bad)
  · rw [prod]
    exact sr.smul sf
  · rw [prod]
    exact fr.smul sr sf

variable {q : ℕ} {U : ℕ → Set E}

/-- A common scalar for a finite family on a disjoint union of open sets. -/
structure Patch (U : ℕ → Set E) (f : ℕ → Fin q → E → ℝ) where
  weight : Smooth E
  value : Fin q → Smooth E
  pos : ∀ n x, x ∈ U n → 0 < weight.val x
  entry : ∀ n i x, x ∈ U n → (value i).val x = weight.val x * f n i x
  flat : ∀ i, FlatAlong (⋃ n, U n)ᶜ (value i).val

theorem patch (op : ∀ n, IsOpen (U n))
    (sep : ∀ ⦃n m x⦄, x ∈ U n → x ∈ U m → n = m) (cp : IsCompact (closure (⋃ n, U n)))
    {f : ℕ → Fin q → E → ℝ} (h : ∀ n i, ContDiffOn ℝ ∞ (f n i) (U n)) :
    Nonempty (Patch U f) := by
  classical
  let F (x : E) (i : Fin q) := if a : ∃ n, x ∈ U n then f a.choose i x else 0
  have eq (n) (x) (hx : x ∈ U n) : F x = fun i ↦ f n i x := by
    have e : ∃ m, x ∈ U m := ⟨n,hx⟩
    funext i
    unfold F
    rw [dite_eq_left e, sep e.choose_spec hx]
  have sf : ContDiffOn ℝ ∞ F (⋃ n, U n) := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have s : ContDiffOn ℝ ∞ (fun y i ↦ f n i y) (U n) := contDiffOn_pi.mpr (h n)
    exact ((s.congr (eq n)).contDiffAt ((op n).mem_nhds hn)).contDiffWithinAt
  obtain ⟨r, _, pos, _, s, flat⟩ := positive_damping (f := F) (isOpen_iUnion op) cp sf
  let g (x : E) := r.val x • F x
  let G (i : Fin q) : Smooth E := ⟨fun x ↦ g x i, contDiff_pi.mp s i⟩
  refine ⟨r, G, fun n x hx ↦ pos x (mem_iUnion.mpr ⟨n,hx⟩), ?_, ?_⟩
  · intro n i x hx
    change r.val x * F x i = _
    rw [eq n x hx]
  intro i x hx k
  let L : (Fin q → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change iteratedFDeriv ℝ k (L ∘ fun y ↦ r.val y • F y) x = 0
  rw [L.iteratedFDeriv_comp_left s.contDiffAt (by simp), flat x hx k]
  apply ContinuousMultilinearMap.ext
  intro v
  exact L.map_zero

end Submersion.Compression
