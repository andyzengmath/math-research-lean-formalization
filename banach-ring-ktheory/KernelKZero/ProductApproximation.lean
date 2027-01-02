module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Uniform approximation by finite sums of products

Let `X` be a compact space and let `A` be a star subalgebra of `C(X, ℂ)` which separates the points
of `X`. By the theorem of Stone and Weierstrass every continuous function `F(x, y)` on `X × X` is a
uniform limit of finite sums of products `f(x) g(y)` with `f` and `g` in `A`
(`exists_sum_mul_near`).
-/

@[expose] public section

namespace KernelKZero

variable {X : Type*} [TopologicalSpace X]

/-- The function `f(x) g(y)` on `X × X`. -/
def tensorMap (f g : C(X, ℂ)) : C(X × X, ℂ) := ⟨fun p ↦ f p.1 * g p.2, by fun_prop⟩

theorem tensorMap_apply (f g : C(X, ℂ)) (p : X × X) : tensorMap f g p = f p.1 * g p.2 := rfl

/-- The linear span of the functions `f(x) g(y)` with `f` and `g` in a star subalgebra `A` of
`C(X, ℂ)`. It is a star subalgebra of `C(X × X, ℂ)`. -/
noncomputable def tensorSubalgebra (A : StarSubalgebra ℂ C(X, ℂ)) :
    StarSubalgebra ℂ C(X × X, ℂ) where
  __ := (Submodule.span ℂ {F | ∃ f ∈ A, ∃ g ∈ A, tensorMap f g = F}).toSubalgebra
    (Submodule.subset_span ⟨1, A.one_mem, 1, A.one_mem, ContinuousMap.ext fun p ↦ mul_one _⟩)
    fun F G hF hG ↦ by
      have h := Submodule.mul_mem_mul hF hG
      rw [Submodule.span_mul_span] at h
      refine Submodule.span_mono ?_ h
      rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, _, ⟨f', hf', g', hg', rfl⟩, rfl⟩
      exact ⟨f * f', A.mul_mem hf hf', g * g', A.mul_mem hg hg',
        ContinuousMap.ext fun p ↦ mul_mul_mul_comm _ _ _ _⟩
  star_mem' := fun {F} hF ↦ by
    change star F ∈ Submodule.span ℂ _
    change F ∈ Submodule.span ℂ _ at hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨f, hf, g, hg, rfl⟩ := hF
      exact Submodule.subset_span ⟨star f, star_mem hf, star g, star_mem hg,
        ContinuousMap.ext fun p ↦ (star_mul' _ _).symm⟩
    | zero => rw [star_zero]; exact zero_mem _
    | add F G _ _ hF hG => rw [star_add]; exact add_mem hF hG
    | smul c F _ hF => rw [star_smul]; exact Submodule.smul_mem _ _ hF

theorem mem_tensorSubalgebra {A : StarSubalgebra ℂ C(X, ℂ)} {F : C(X × X, ℂ)} :
    F ∈ tensorSubalgebra A ↔ F ∈ Submodule.span ℂ {F | ∃ f ∈ A, ∃ g ∈ A, tensorMap f g = F} := .rfl

theorem separatesPoints_tensorSubalgebra {A : StarSubalgebra ℂ C(X, ℂ)} (hA : A.SeparatesPoints) :
    (tensorSubalgebra A).SeparatesPoints := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  by_cases hx : x = x'
  · have hy : y ≠ y' := fun hy ↦ h (by rw [hx, hy])
    obtain ⟨_, ⟨g, hg, rfl⟩, hgy⟩ := hA hy
    refine ⟨_, ⟨tensorMap 1 g, Submodule.subset_span ⟨1, A.one_mem, g, hg, rfl⟩, rfl⟩, ?_⟩
    simpa [tensorMap_apply] using hgy
  · obtain ⟨_, ⟨f, hf, rfl⟩, hfx⟩ := hA hx
    refine ⟨_, ⟨tensorMap f 1, Submodule.subset_span ⟨f, hf, 1, A.one_mem, rfl⟩, rfl⟩, ?_⟩
    simpa [tensorMap_apply] using hfx

/-- **Approximation by products.** Let `A` be a star subalgebra of `C(X, ℂ)` which separates the
points of the compact space `X`. Then every continuous function on `X × X` is a uniform limit of
finite sums of products `f(x) g(y)` with `f` and `g` in `A`. -/
theorem exists_sum_mul_near [CompactSpace X] {A : StarSubalgebra ℂ C(X, ℂ)}
    (hA : A.SeparatesPoints) (F : C(X × X, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (f g : Fin m → C(X, ℂ)), (∀ i, f i ∈ A) ∧ (∀ i, g i ∈ A) ∧
      ∀ x y, ‖F (x, y) - ∑ i, f i x * g i y‖ < ε := by
  have h : F ∈ (tensorSubalgebra A).topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separatesPoints_tensorSubalgebra hA)]
    trivial
  obtain ⟨G, hG, hFG⟩ := Metric.mem_closure_iff.1 h ε hε
  obtain ⟨m, c, H, rfl⟩ := Submodule.mem_span_set'.1 (mem_tensorSubalgebra.1 hG)
  choose f hf g hg hfg using fun i ↦ (H i).2
  refine ⟨m, fun i ↦ c i • f i, g, fun i ↦ A.smul_mem (hf i) _, hg, fun x y ↦ ?_⟩
  rw [dist_eq_norm] at hFG
  refine lt_of_eq_of_lt ?_ ((ContinuousMap.norm_coe_le_norm _ (x, y)).trans_lt hFG)
  simp [← hfg, tensorMap_apply, mul_assoc]

end KernelKZero
