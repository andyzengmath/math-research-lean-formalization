module

public import KernelJets.Coordinates

/-!
# Flatness in terms of Taylor coefficients

Let `P` be a real normed space and `F(y, z)` a smooth function on `ℝ × P`. If all its derivatives
with respect to `y` vanish at the points `(y₀, z)` with a fixed number `y₀`, then all its
derivatives vanish at these points, because the derivatives with respect to `y` vanish there for all
`z` (`isFlatOn_iff_iteratedDeriv_left`).

The same holds for smooth functions on `(ℝ ⧸ Γ) × P`, where `Γ` is a subgroup of `ℝ`, and for a
coordinate at a point `p` of `ℝ ⧸ Γ`. Such a function is flat on `{p} × P` if and only if all its
Taylor coefficients at `p` are zero (`isFlatOn_iff_taylor`).
-/

@[expose] public section

open Filter HUnital Set Topology
open scoped ContDiff Nat

namespace KernelJets

/-- If `f` is smooth and flat on `A`, and `h` is smooth, then `f ∘ h` is flat on the preimage of `A`
under `h`. -/
theorem isFlatOn_comp {X Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : X → G}
    {A : Set X} (hfA : IsFlatOn f A) (hf : ContDiff ℝ ∞ f) {h : Y → X} (hh : ContDiff ℝ ∞ h) :
    IsFlatOn (fun y ↦ f (h y)) (h ⁻¹' A) := by
  intro j y hy
  let D : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), ‖iteratedFDeriv ℝ i h y‖
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have h₁ := norm_iteratedFDeriv_comp_le (n := j) (C := 0) (D := D) hf hh
    (by exact_mod_cast le_top) y (fun i _ ↦ by rw [hfA i _ hy, norm_zero]) fun i hi hij ↦ by
      have h₂ : ‖iteratedFDeriv ℝ i h y‖ ≤ D :=
        (Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i h y‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hij))).trans (le_add_of_nonneg_left zero_le_one)
      exact h₂.trans (le_self_pow₀ hD (Nat.one_le_iff_ne_zero.1 hi))
  rw [mul_zero, zero_mul] at h₁
  exact norm_le_zero_iff.1 h₁

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- For a smooth function on `ℝ × P` the derivative of order `j + 1` with respect to the first
variable is the derivative of the one of order `j` in the direction `(1, 0)`. -/
theorem iteratedDeriv_succ_left {F : ℝ × P → ℂ} (hF : ContDiff ℝ ∞ F) (j : ℕ) (q : ℝ × P) :
    iteratedDeriv (j + 1) (fun y ↦ F (y, q.2)) q.1 =
      fderiv ℝ (fun q : ℝ × P ↦ iteratedDeriv j (fun y ↦ F (y, q.2)) q.1) q (1, 0) := by
  rw [iteratedDeriv_succ]
  have h₁ : HasDerivAt (fun u : ℝ ↦ (u, q.2)) (1, 0) q.1 :=
    HasDerivAt.prodMk (hasDerivAt_id q.1) (hasDerivAt_const q.1 q.2)
  exact (((SmoothKernels.contDiff_iteratedDeriv_left hF j).1.differentiable (by simp)
    (q.1, q.2)).hasFDerivAt.comp_hasDerivAt q.1 h₁).deriv

/-- For a smooth function on `ℝ × P` the derivatives with respect to the first variable commute with
the derivative in the direction of a vector `w`. -/
theorem iteratedDeriv_fderiv_apply {F : ℝ × P → ℂ} (hF : ContDiff ℝ ∞ F) (w : ℝ × P) (j : ℕ)
    (q : ℝ × P) : iteratedDeriv j (fun y ↦ fderiv ℝ F (y, q.2) w) q.1 =
      fderiv ℝ (fun q : ℝ × P ↦ iteratedDeriv j (fun y ↦ F (y, q.2)) q.1) q w := by
  have hw {H : ℝ × P → ℂ} (hH : ContDiff ℝ ∞ H) (v w : ℝ × P) (q : ℝ × P) :
      fderiv ℝ (fun q ↦ fderiv ℝ H q v) q w = fderiv ℝ (fderiv ℝ H) q w v := by
    have h₁ : DifferentiableAt ℝ (fderiv ℝ H) q :=
      (hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) q
    rw [fderiv_clm_apply h₁ (differentiableAt_const v)]
    simp
  induction j generalizing q with
  | zero => simp only [iteratedDeriv_zero]
  | succ j ih =>
    have hw' : ContDiff ℝ ∞ fun q ↦ fderiv ℝ F q w :=
      (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have h₁ := (SmoothKernels.contDiff_iteratedDeriv_left hF j).1
    rw [iteratedDeriv_succ_left hw' j q, funext ih, hw h₁,
      (h₁.contDiffAt.isSymmSndFDerivAt (by simp)).eq, ← hw h₁]
    exact congrArg (fun H : ℝ × P → ℂ ↦ fderiv ℝ H q w)
      (funext fun q ↦ (iteratedDeriv_succ_left hF j q).symm)

/-- A smooth function `F(y, z)` on `ℝ × P` is flat at the points `(y, z)` with a fixed `y` if and
only if all its derivatives with respect to the first variable vanish at these points. -/
theorem isFlatOn_iff_iteratedDeriv_left {F : ℝ × P → ℂ} (hF : ContDiff ℝ ∞ F) (y : ℝ) :
    IsFlatOn F ({y} ×ˢ univ) ↔ ∀ j z, iteratedDeriv j (fun y ↦ F (y, z)) y = 0 := by
  refine ⟨fun h j z ↦ ?_, fun h ↦ ?_⟩
  · rw [iteratedDeriv_prodMk_left hF, h j (y, z) ⟨rfl, mem_univ z⟩]
    rfl
  -- all partial derivatives of `F` have the same property
  refine (isFlatOn_iff_partialDeriv (Module.Basis.ofVectorSpace ℝ (ℝ × P)) hF).2 fun l ↦ ?_
  suffices h₁ : ∀ G : ℝ × P → ℂ, G = l.foldr (fun i g q ↦
      fderiv ℝ g q (Module.Basis.ofVectorSpace ℝ (ℝ × P) i)) F → ContDiff ℝ ∞ G ∧
        ∀ j z, iteratedDeriv j (fun y ↦ G (y, z)) y = 0 by
    rintro ⟨y', z⟩ ⟨rfl : y' = y, -⟩
    simpa only [iteratedDeriv_zero] using (h₁ _ rfl).2 0 z
  induction l with
  | nil => rintro G rfl; exact ⟨hF, h⟩
  | cons i l ih =>
    rintro G rfl
    obtain ⟨hG, hG₀⟩ := ih _ rfl
    rw [List.foldr_cons]
    set G := l.foldr (fun i g q ↦ fderiv ℝ g q (Module.Basis.ofVectorSpace ℝ (ℝ × P) i)) F
    set w := Module.Basis.ofVectorSpace ℝ (ℝ × P) i
    refine ⟨(hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, fun j z ↦ ?_⟩
    have h₁ := (SmoothKernels.contDiff_iteratedDeriv_left hG j).1
    have h₂ : w = w.1 • ((1 : ℝ), (0 : P)) + (0, w.2) := by ext <;> simp
    have h₃ : fderiv ℝ (fun q : ℝ × P ↦ iteratedDeriv j (fun y ↦ G (y, q.2)) q.1) (y, z)
        (0, w.2) = 0 := by
      have h₄ : HasFDerivAt (fun z : P ↦ (y, z)) (ContinuousLinearMap.inr ℝ ℝ P) z :=
        hasFDerivAt_prodMk_right y z
      have h₅ := ((h₁.differentiable (by simp) (y, z)).hasFDerivAt.comp z h₄)
      have h₆ : (fun q : ℝ × P ↦ iteratedDeriv j (fun y ↦ G (y, q.2)) q.1) ∘ (fun z : P ↦ (y, z)) =
          fun _ ↦ 0 := funext fun z ↦ hG₀ j z
      rw [h₆] at h₅
      exact (DFunLike.congr_fun (h₅.unique (hasFDerivAt_const 0 z)) w.2)
    rw [iteratedDeriv_fderiv_apply hG w j (y, z), h₂, map_add, map_smul, h₃,
      ← iteratedDeriv_succ_left hG j (y, z), hG₀, smul_zero, add_zero]

/-- Let `F(x, z)` be a smooth function on `(ℝ ⧸ Γ) × P` and `ψ` a coordinate at the point `p`. All
derivatives of `F` vanish at the points of `{p} × P` if and only if, for every `z`, all derivatives
of `y ↦ F(ψ(y), z)` vanish at `y = 0`. Here the derivatives of `F` are those of the corresponding
function on `ℝ × P`. -/
theorem isFlatOn_iff_taylor {Γ : AddSubgroup ℝ} {p : ℝ ⧸ Γ} (ψ : LocalParam Γ p)
    {F : (ℝ ⧸ Γ) × P → ℂ} (hF : ContDiff ℝ ∞ fun q : ℝ × P ↦ F (q.1, q.2)) :
    IsFlatOn (fun q : ℝ × P ↦ F (q.1, q.2)) ({x : ℝ | (x : ℝ ⧸ Γ) = p} ×ˢ univ) ↔
      ∀ j z, iteratedDeriv j (fun y ↦ F (ψ y, z)) 0 = 0 := by
  have hψ : ContDiff ℝ ∞ fun q : ℝ × P ↦ (ψ q.1, q.2) :=
    (ψ.contDiff.comp contDiff_fst).prodMk contDiff_snd
  rw [← isFlatOn_iff_iteratedDeriv_left (F := fun q : ℝ × P ↦ F (ψ q.1, q.2)) (hF.comp hψ) 0]
  refine ⟨fun h ↦ (isFlatOn_comp h hF hψ).mono ?_, fun h ↦ ?_⟩
  · rintro ⟨y, z⟩ ⟨rfl : y = 0, -⟩
    exact ⟨ψ.map_zero, mem_univ z⟩
  rintro j ⟨x, z⟩ ⟨hx : (x : ℝ ⧸ Γ) = p, -⟩
  -- if `g` is the local inverse of `ψ`, then `F(x, z) = F(ψ(g(x)), z)` near the point `(ψ 0, z)`
  obtain ⟨g, hg, hgψ, hψg⟩ := exists_contDiff_localInverse
    (Eventually.of_forall fun x ↦ ψ.contDiff.contDiffAt) ψ.deriv_ne_zero
  have hg' : ContDiff ℝ ∞ fun q : ℝ × P ↦ (g q.1, q.2) :=
    (hg.comp contDiff_fst).prodMk contDiff_snd
  have h₁ : iteratedFDeriv ℝ j (fun q : ℝ × P ↦ F (q.1, q.2)) (ψ 0, z) = 0 := by
    have h₂ : (fun q : ℝ × P ↦ F (ψ (g q.1), q.2)) =ᶠ[𝓝 (ψ 0, z)] fun q ↦ F (q.1, q.2) := by
      filter_upwards [(continuous_fst.tendsto (ψ 0, z)).eventually hψg] with q hq
      rw [hq]
    rw [← (h₂.iteratedFDeriv ℝ j).eq_of_nhds]
    exact isFlatOn_comp h (hF.comp hψ) hg' j (ψ 0, z) ⟨hgψ.self_of_nhds, mem_univ z⟩
  have h₃ : x - ψ 0 ∈ Γ := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, hx, ψ.map_zero, sub_self]
  have h₄ (q : ℝ × P) : F ((q + (ψ 0 - x, 0)).1, (q + (ψ 0 - x, 0)).2) = F (q.1, q.2) := by
    have h₅ : ((q.1 + (ψ 0 - x) : ℝ) : ℝ ⧸ Γ) = q.1 := by
      rw [QuotientAddGroup.mk_add, ← neg_sub, QuotientAddGroup.mk_neg,
        (QuotientAddGroup.eq_zero_iff _).2 h₃, neg_zero, add_zero]
    change F ((q.1 + (ψ 0 - x) : ℝ), q.2 + 0) = F (q.1, q.2)
    rw [h₅, add_zero]
  have h₆ := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := fun q : ℝ × P ↦ F (q.1, q.2)) j
    (ψ 0 - x, 0) (x, z)
  rw [funext h₄] at h₆
  rw [h₆, Prod.mk_add_mk, add_sub_cancel, add_zero, h₁]

end KernelJets
