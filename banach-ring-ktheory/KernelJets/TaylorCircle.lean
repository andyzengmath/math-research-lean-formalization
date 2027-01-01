module

public import KernelJets.Coordinates

/-!
# Smooth functions on a circle with given Taylor coefficients

Let `p i` be finitely many different points of the circle `ℝ ⧸ ℤ T`, with a coordinate at every
point, let `K` be a compact subset of a real normed space `P`, and let `a i j` be smooth functions
on `P` with support in `K`. There is a smooth function `F(x, z)` on the product of the circle and
`P` which vanishes for `z ∉ K` and has the Taylor coefficients `a i j` at the point `p i`
(`exists_taylor_eq`).

For every `i`, Lemma A.3 (`exists_contDiff_taylor_eq`) gives a function of the coordinate at `p i`
and of `z`. To define these functions on the whole circle, the proof uses the periodic functions
`s i x = sin (2 π (x - ψ i 0) / T)` and `c i x = cos (2 π (x - ψ i 0) / T)`. Near `p i` the
coordinate is a smooth function of `s i`. A cutoff function of `c i` is `1` near `p i` and `0` near
the other points, because `c i x = 1` only at `p i`.
-/

@[expose] public section

open Filter HUnital Set Topology
open scoped ContDiff Nat

namespace KernelJets

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Borel's lemma at finitely many points of a circle, with parameters and common support. Let `p i`
be finitely many different points of `ℝ ⧸ ℤ T` with coordinates `ψ i`, and let `a i j` be smooth
functions on the real normed space `P` with support in the compact set `K`. There is a smooth
function `F(x, z)` on the product of the circle and `P` which vanishes for `z ∉ K`, such that
`(∂/∂y)ʲ F(ψ i y, z) / j!` at `y = 0` is `a i j z` for all `i`, `j` and `z`. -/
theorem exists_taylor_eq {T : ℝ} [hT : Fact (0 < T)] {ι : Type*} [Finite ι] {p : ι → AddCircle T}
    (hp : Function.Injective p) (ψ : ∀ i, LocalParam (AddSubgroup.zmultiples T) (p i)) {K : Set P}
    (hK : IsCompact K) {a : ι → ℕ → P → ℂ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (haK : ∀ i j, tsupport (a i j) ⊆ K) :
    ∃ F : AddCircle T × P → ℂ, ContDiff ℝ ∞ (fun q : ℝ × P ↦ F (q.1, q.2)) ∧
      (∀ x, ∀ z ∉ K, F (x, z) = 0) ∧
      ∀ i j z, iteratedDeriv j (fun y ↦ F (ψ i y, z)) 0 / j ! = a i j z := by
  have := Fintype.ofFinite ι
  -- periodic functions which are `0` and `1` at the point `p i`, and the second one only there
  let w : ℝ := 2 * Real.pi / T
  have hw : w ≠ 0 := div_ne_zero (by positivity) hT.out.ne'
  have hwT : w * T = 2 * Real.pi := div_mul_cancel₀ _ hT.out.ne'
  let s (i : ι) (x : ℝ) : ℝ := Real.sin (w * (x - ψ i 0))
  let c (i : ι) (x : ℝ) : ℝ := Real.cos (w * (x - ψ i 0))
  have hw' (i : ι) (x : ℝ) : w * (x + T - ψ i 0) = w * (x - ψ i 0) + 2 * Real.pi := by
    rw [← hwT]; ring
  have hs (i : ι) : ContDiff ℝ ∞ (s i) :=
    Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hc (i : ι) : ContDiff ℝ ∞ (c i) :=
    Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hc₁ (i : ι) : c i (ψ i 0) = 1 := by simp [c]
  have hc₂ {i k : ι} (hik : k ≠ i) : c i (ψ k 0) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h
    refine hik (hp ?_)
    rw [← (ψ k).map_zero, ← (ψ i).map_zero]
    refine (QuotientAddGroup.eq.2 ⟨-n, ?_⟩)
    have h₁ : w * (n * T) = w * (ψ k 0 - ψ i 0) := by rw [← hn, ← hwT]; ring
    have h₂ := mul_left_cancel₀ hw h₁
    simp only [zsmul_eq_mul, Int.cast_neg]
    linarith
  -- a smooth function `g` which is inverse to `y ↦ s i (ψ i y)` near `0`
  have hg (i : ι) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 0, g (s i (ψ i y)) = y := by
    have h₁ : HasDerivAt (fun y ↦ s i (ψ i y))
        (Real.cos (w * (ψ i 0 - ψ i 0)) * (w * deriv (ψ i) 0)) 0 :=
      (((((ψ i).contDiff.differentiable (by simp) 0).hasDerivAt).sub_const _).const_mul w).sin
    obtain ⟨g, hg, h, -⟩ := exists_contDiff_localInverse (f := fun y ↦ s i (ψ i y)) (a := 0)
      (.of_forall fun y ↦ ((hs i).comp (ψ i).contDiff).contDiffAt) (by
        rw [h₁.deriv, sub_self, mul_zero, Real.cos_zero, one_mul]
        exact mul_ne_zero hw (ψ i).deriv_ne_zero)
    exact ⟨g, hg, h⟩
  choose g hg hgs using hg
  -- cutoff functions
  have hr (i : ι) : ∃ r : ℝ, 0 < r ∧ ∀ k ≠ i, r < dist (c i (ψ k 0)) 1 := by
    have h₁ : {k | k ≠ i}.Finite := toFinite _
    have h₂ : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k ∈ {k | k ≠ i}, r < dist (c i (ψ k 0)) 1 :=
      h₁.eventually_all.2 fun k hk ↦
        nhdsWithin_le_nhds (eventually_lt_nhds (dist_pos.2 (hc₂ hk)))
    obtain ⟨r, hr, hr₀⟩ := (h₂.and self_mem_nhdsWithin).exists
    exact ⟨r, hr₀, hr⟩
  choose r hr₀ hr using hr
  let θ (i : ι) : ContDiffBump (1 : ℝ) := ⟨r i / 2, r i, half_pos (hr₀ i), half_lt_self (hr₀ i)⟩
  choose F hF _ hFK hFa using fun i ↦ exists_contDiff_taylor_eq hK (U := univ) univ_mem
    (ha i) (haK i)
  let H (x : ℝ) (z : P) : ℂ := ∑ i, θ i (c i x) • F i (g i (s i x), z)
  have hH : Function.Periodic H T := by
    intro x
    funext z
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [c, s, hw', Real.cos_add_two_pi, Real.sin_add_two_pi]
  refine ⟨fun q ↦ hH.lift q.1 q.2, ?_, ?_, fun i j z ↦ ?_⟩
  · change ContDiff ℝ ∞ fun q : ℝ × P ↦ ∑ i, θ i (c i q.1) • F i (g i (s i q.1), q.2)
    exact ContDiff.sum fun i _ ↦ ((θ i).contDiff.comp ((hc i).comp contDiff_fst)).smul
      ((hF i).comp (((hg i).comp ((hs i).comp contDiff_fst)).prodMk contDiff_snd))
  · intro x z hz
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h₁ : F i (g i (s i x), z) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (hFK i h).2
    rw [h₁, smul_zero]
  · have h₁ : (fun y ↦ H (ψ i y) z) =ᶠ[𝓝 0] fun y ↦ F i (y, z) := by
      have h₂ (k : ι) : Tendsto (fun y ↦ c k (ψ i y)) (𝓝 0) (𝓝 (c k (ψ i 0))) :=
        ((hc k).comp (ψ i).contDiff).continuous.tendsto 0
      have h₃ : ∀ᶠ y in 𝓝 0, ∀ k ≠ i, θ k (c k (ψ i y)) = 0 := by
        refine eventually_all.2 fun k ↦ ?_
        by_cases hk : k = i
        · exact .of_forall fun y h ↦ (h hk).elim
        · filter_upwards [((h₂ k).dist tendsto_const_nhds).eventually_const_lt
            (hr k i (Ne.symm hk))] with y hy _
          exact (θ k).zero_of_le_dist hy.le
      have h₄ : ∀ᶠ y in 𝓝 0, θ i (c i (ψ i y)) = 1 := by
        have h₅ := h₂ i
        rw [hc₁] at h₅
        exact h₅.eventually (θ i).eventuallyEq_one
      filter_upwards [h₃, h₄, hgs i] with y hy₃ hy₄ hy₅
      change ∑ k, θ k (c k (ψ i y)) • F k (g k (s k (ψ i y)), z) = F i (y, z)
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by rw [hy₃ k hk, zero_smul]) (by simp), hy₄, hy₅,
        one_smul]
    exact (congrArg (· / (j ! : ℂ)) (h₁.iteratedDeriv_eq j)).trans (hFa i j z)

end KernelJets
