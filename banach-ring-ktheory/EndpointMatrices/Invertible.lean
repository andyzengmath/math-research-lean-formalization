module

public import EndpointMatrices.Borel
public import EndpointMatrices.Path
public import Mathlib.Topology.Instances.Matrix

/-!
# Lifting invertible matrices from the endpoints of an interval

For `a < b`, two invertible matrices of formal power series of the same size, one for each endpoint
of `[a, b]`, are the Taylor series of one invertible matrix of extendible smooth functions
(`exists_generalLinearGroup_taylor_eq`).

By Borel's lemma there is a smooth matrix `F` with the given Taylor series, and there is a smooth
path `Γ` of invertible matrices with `Γ(a) = F(a)` and `Γ(b) = F(b)`. For `x` near an endpoint the
segment from `Γ(x)` to `F(x)` consists of invertible matrices. With a cutoff `χ` which has values in
`[0, 1]`, is `1` near the endpoints and vanishes outside this neighbourhood, `Γ + χ (F - Γ)` is
invertible everywhere and has the same Taylor series as `F`.
-/

@[expose] public section

open Set PowerSeries
open scoped ContDiff Nat Topology

namespace EndpointMatrices

variable {a b : ℝ} {n : Type*} [Fintype n] [DecidableEq n]

/-- If two smooth matrices `F` and `Γ` agree at the points of a closed set `Z` and `Γ` is invertible
everywhere, then a smooth matrix which is invertible everywhere agrees with `F` near `Z`. -/
theorem exists_contDiff_det_ne_zero_eventuallyEq {F Γ : ℝ → Matrix n n ℂ} {Z : Set ℝ}
    (hZ : IsClosed Z) (hF : ∀ i j, ContDiff ℝ ∞ fun x ↦ F x i j)
    (hΓ : ∀ i j, ContDiff ℝ ∞ fun x ↦ Γ x i j) (hFΓ : ∀ x ∈ Z, F x = Γ x)
    (hdet : ∀ x, (Γ x).det ≠ 0) :
    ∃ G : ℝ → Matrix n n ℂ, (∀ i j, ContDiff ℝ ∞ fun x ↦ G x i j) ∧ (∀ x, (G x).det ≠ 0) ∧
      ∀ x ∈ Z, G =ᶠ[𝓝 x] F := by
  have hFc : Continuous F := continuous_matrix fun i j ↦ (hF i j).continuous
  have hΓc : Continuous Γ := continuous_matrix fun i j ↦ (hΓ i j).continuous
  let W : Set ℝ := {x | ∀ s ∈ Icc (0 : ℝ) 1, (Γ x + s • (F x - Γ x)).det ≠ 0}
  have hW : Z ⊆ interior W := by
    intro x hx
    rw [mem_interior_iff_mem_nhds]
    have hc : Continuous fun y : ℝ × ℝ ↦ (Γ y.1 + y.2 • (F y.1 - Γ y.1)).det := by fun_prop
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ ↦ ?_
    refine hc.continuousAt.eventually_ne ?_
    simpa [hFΓ x hx] using hdet x
  obtain ⟨χ, hχ₁, hχ₀, hχ⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ ℝ) hZ hW
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun x ↦ Γ x + χ x • (F x - Γ x), fun i j ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hΓ i j).add (hχs.smul ((hF i j).sub (hΓ i j)))
  · by_cases hx : x ∈ W
    · exact hx _ (hχ x)
    · simpa [hχ₀ x hx] using hdet x
  · filter_upwards [hχ₁.filter_mono (nhds_le_nhdsSet hx)] with y hy
    simp [hy]

/-- For `a < b`, any two invertible matrices of formal power series of the same size are the Taylor
series at `a` and at `b` of one invertible matrix of extendible smooth functions. -/
theorem exists_generalLinearGroup_taylor_eq (h : a < b) (U V : GL n ℂ⟦X⟧) :
    ∃ G : GL n (smoothExt a b),
      Matrix.GeneralLinearGroup.map (taylor h ⟨a, left_mem_Icc.2 h.le⟩) G = U ∧
      Matrix.GeneralLinearGroup.map (taylor h ⟨b, right_mem_Icc.2 h.le⟩) G = V := by
  have hF (i j : n) := exists_contDiff_iteratedDeriv_eq_two h.ne
    (fun k ↦ (k ! : ℂ) * coeff k (U.1 i j)) (fun k ↦ (k ! : ℂ) * coeff k (V.1 i j))
  choose F hF hFa hFb using hF
  have hdet (W : GL n ℂ⟦X⟧) : (W.1.map (constantCoeff (R := ℂ))).det ≠ 0 :=
    (Matrix.GeneralLinearGroup.map (constantCoeff (R := ℂ)) W).det_ne_zero
  obtain ⟨Γ, hΓ, hΓa, hΓb, hΓdet⟩ := exists_contDiff_path h.ne (hdet U) (hdet V)
  have hval (W : Matrix n n ℂ⟦X⟧) (i j : n) (x : ℝ)
      (hx : ∀ k, iteratedDeriv k (F i j) x = (k ! : ℂ) * coeff k (W i j)) :
      F i j x = constantCoeff (W i j) := by
    simpa using hx 0
  obtain ⟨G, hG, hGdet, hGF⟩ := exists_contDiff_det_ne_zero_eventuallyEq
    (F := fun x ↦ .of fun i j ↦ F i j x) (Γ := Γ) (Z := {a, b}) (Set.toFinite _).isClosed hF hΓ
    (by
      rintro x (rfl | rfl)
      · ext i j
        rw [hΓa]
        exact hval U.1 i j x (hFa i j)
      · ext i j
        rw [hΓb]
        exact hval V.1 i j x (hFb i j)) hΓdet
  let M : Matrix n n (smoothExt a b) := .of fun i j ↦ smoothExt.ofContDiff _ (hG i j)
  have hM : IsUnit M := smoothExt.isUnit_matrix_iff.2 fun x ↦ hGdet x
  have hseries (x : Icc a b) (hx : x.1 ∈ ({a, b} : Set ℝ)) (W : GL n ℂ⟦X⟧)
      (hW : ∀ i j k, iteratedDeriv k (F i j) x = (k ! : ℂ) * coeff k (W.1 i j)) :
      Matrix.GeneralLinearGroup.map (taylor h x) hM.unit = W := by
    ext i j k
    rw [Matrix.GeneralLinearGroup.map_apply]
    refine (coeff_taylor_ofContDiff h x _ (hG i j) k).trans ?_
    have h₁ : (fun y ↦ G y i j) =ᶠ[𝓝 x.1] F i j :=
      (hGF x hx).mono fun y hy ↦ congrFun (congrFun hy i) j
    rw [h₁.iteratedDeriv_eq, hW, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]
  exact ⟨hM.unit, hseries ⟨a, _⟩ (.inl rfl) U hFa, hseries ⟨b, _⟩ (.inr rfl) V hFb⟩

end EndpointMatrices
