module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Zero sets of real analytic maps in smooth coordinates

Let `h` be a real analytic map and `φ` a smooth change of coordinates. Suppose that in the
coordinates `(s, w, z)` the zero set of `h ∘ φ` near the point `(s₀, 0, z₀)` is given by `w = 0` and
`s ∈ K`, where `K` is a set of real numbers, and that the derivative of `h ∘ φ` at this point is
injective on the vectors `(0, w, 0)`. If `s₀` is an accumulation point of `K`, then `K` is a
neighborhood of `s₀` (`mem_nhds_of_analytic_zeros`). So `K` is not a Cantor set that contains `s₀`.

The proof uses the inverse function theorem for analytic maps and the identity theorem for functions
of one variable. By the assumption on the derivative, suitable components of `h` are a part of a
system of analytic coordinates. In these coordinates there is an analytic curve on which these
components of `h` vanish and along which `s` has a nonzero derivative at `s₀`. On this curve `h`
vanishes at the points with `s ∈ K` and at no others. The zeros of an analytic function of one
variable are isolated, or the function vanishes near the point.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Resolution

/-- The identity theorem for an analytic function `f` of one variable whose zeros are the points
with `σ t ∈ K`, where `σ` has a nonzero derivative. -/
private theorem analyticZeros_dichotomy {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} (hf : AnalyticAt ℝ f 0) {σ : ℝ → ℝ} (hσ : HasStrictDerivAt σ 1 0) {K : Set ℝ}
    (zeros : ∀ᶠ t in 𝓝 0, f t = 0 ↔ σ t ∈ K) (acc : AccPt (σ 0) (𝓟 K)) : K ∈ 𝓝 (σ 0) := by
  have map := hσ.map_nhds_eq one_ne_zero
  obtain h | h := hf.eventually_eq_zero_or_eventually_ne_zero
  · rw [← map, mem_map]
    filter_upwards [zeros, h] with t ht h₀ using ht.mp h₀
  · rw [accPt_iff_frequently, ← map, frequently_map] at acc
    obtain ⟨t, ⟨ne, mem⟩, iff, hne⟩ :=
      (acc.and_eventually (zeros.and (eventually_nhdsWithin_iff.mp h))).exists
    exact absurd (iff.mpr mem) (hne fun e ↦ ne (congrArg σ e))

private theorem analyticZeros_line {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (p v : P) :
    HasStrictDerivAt (fun t : ℝ ↦ p + t • v) v 0 :=
  (((hasStrictDerivAt_id (0 : ℝ)).smul_const v).const_add p).congr_deriv (one_smul _ _)

/-- If a function vanishes at points of a line that accumulate at `p`, then it vanishes at `p`, and
its derivative at `p` in the direction of the line is zero. -/
private theorem analyticZeros_frequently {P H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {f : P → H} {f' : P →L[ℝ] H} {p v : P}
    (hf : HasFDerivAt f f' p) (freq : ∃ᶠ t : ℝ in 𝓝[≠] 0, f (p + t • v) = 0) :
    f p = 0 ∧ f' v = 0 := by
  have deriv : HasDerivAt (fun t : ℝ ↦ f (p + t • v)) (f' v) 0 :=
    hf.comp_hasDerivAt_of_eq 0 (analyticZeros_line p v).hasDerivAt (by simp)
  constructor <;> by_contra ne
  · obtain ⟨t, h₀, h₁⟩ := (freq.and_eventually (nhdsWithin_le_nhds
      (deriv.continuousAt.eventually_ne (y := 0) (by simpa using ne)))).exists
    exact h₁ h₀
  · obtain ⟨t, h₀, h₁⟩ := (freq.and_eventually (deriv.eventually_ne (c := 0) ne)).exists
    exact h₁ h₀

section Projection

variable {P G H : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup H]
  [NormedSpace ℝ H] {π : P →L[ℝ] P} {Λ : H →L[ℝ] P}

/-- Let the derivative of `Λ ∘ f` at `p` be the projection `π`. If `u` is a point near `p` where
`π ∘ Λ ∘ f` vanishes, and `f` vanishes at the projection `u - π u` of `u`, then `π u = 0`. -/
private theorem analyticZeros_retract [CompleteSpace P] {f : P → H} {p : P}
    (strict : HasStrictFDerivAt (fun u ↦ Λ (f u)) π p) (idem : ∀ u, π (π u) = π u)
    (hp : π p = 0) : ∀ᶠ u in 𝓝 p, π (Λ (f u)) = 0 → f (u - π u) = 0 → π u = 0 := by
  let N : P →L[ℝ] P := .id ℝ P - π
  have N_apply (u : P) : N u = u - π u := rfl
  have s : HasStrictFDerivAt (fun u ↦ N u + π (Λ (f u)))
      (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) p := by
    refine (N.hasStrictFDerivAt.add (π.hasStrictFDerivAt.comp p strict)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [N, idem]
  have near : ∀ᶠ u in 𝓝 p, u ∈ (s.toOpenPartialHomeomorph _).source :=
    (s.toOpenPartialHomeomorph _).open_source.mem_nhds s.mem_toOpenPartialHomeomorph_source
  have tendsto : Tendsto N (𝓝 p) (𝓝 p) := by
    simpa [N_apply, hp] using N.continuous.tendsto p
  filter_upwards [near, tendsto.eventually near] with u hu hN h₀ h₁
  have eq : N u = u := (s.toOpenPartialHomeomorph _).injOn hN hu <| by
    change N (N u) + π (Λ (f (N u))) = N u + π (Λ (f u))
    rw [h₀, N_apply u, h₁]
    simp [N, idem]
  exact sub_eq_self.mp eq

variable [NormedAddCommGroup G] [NormedSpace ℝ G] {h : G → H}

/-- Let `h` be analytic near a zero `q`, and let the derivative of `Λ ∘ h` at `q` be `π ∘ M`, where
`M` is an isomorphism and `π` a projection. For a vector `e` in the kernel of `π` there is an
analytic curve through `q` in the zero set of `π ∘ Λ ∘ h` with the derivative `M⁻¹ e`. -/
private theorem analyticZeros_curve [CompleteSpace G] {q : G} (hh : AnalyticAt ℝ h q)
    (zero : h q = 0) (idem : ∀ u, π (π u) = π u) {M : G ≃L[ℝ] P}
    (deriv : ∀ v, Λ (fderiv ℝ h q v) = π (M v)) {e : P} (he : π e = 0) :
    ∃ c : ℝ → G, AnalyticAt ℝ c 0 ∧ c 0 = q ∧ HasStrictDerivAt c (M.symm e) 0 ∧
      ∀ᶠ t in 𝓝 0, π (Λ (h (c t))) = 0 := by
  -- the component of `ψ` in the image of `π` is `π ∘ Λ ∘ h`, the other one is linear
  let N : P →L[ℝ] P := .id ℝ P - π
  have πN (u : P) : π (N u) = 0 := by simp [N, idem]
  let ψ (v : G) : P := N (M v) + π (Λ (h v))
  have aψ : AnalyticAt ℝ ψ q :=
    ((N.comp (M : G →L[ℝ] P)).analyticAt _).add (((π.comp Λ).analyticAt _).comp hh)
  have dψ : HasStrictFDerivAt ψ (M : G →L[ℝ] P) q := by
    refine (((N.comp (M : G →L[ℝ] P)).hasStrictFDerivAt (x := q)).add
      ((π.comp Λ).hasStrictFDerivAt.comp q hh.hasStrictFDerivAt)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [N, deriv, idem]
  let R := dψ.toOpenPartialHomeomorph ψ
  have start : ψ q + (0 : ℝ) • e = ψ q := by rw [zero_smul, add_zero]
  have center : R.symm (ψ q + (0 : ℝ) • e) = q := by
    rw [start]
    exact dψ.localInverse_apply_image
  refine ⟨fun t ↦ R.symm (ψ q + t • e), ?_, center, ?_, ?_⟩
  · exact (R.analyticAt_symm' dψ.mem_toOpenPartialHomeomorph_source aψ
      dψ.hasFDerivAt.fderiv).comp_of_eq (by fun_prop) start
  · have inverse := dψ.to_localInverse
    rw [← start] at inverse
    exact inverse.comp_hasStrictDerivAt 0 (analyticZeros_line _ _)
  · have right : ∀ᶠ y in 𝓝 (ψ q + (0 : ℝ) • e), ψ (R.symm y) = y := by
      rw [start]
      exact dψ.eventually_right_inverse
    filter_upwards [(analyticZeros_line _ _).hasDerivAt.continuousAt.eventually right] with t ht
    have := congrArg π ht
    simpa [ψ, zero, πN, idem, he] using this

/-- The theorem below for the coordinates given by a projection `π` and a linear function `σ`. -/
private theorem analyticZeros_projection [CompleteSpace P] {φ : P → G} {p : P} {L : P ≃L[ℝ] G}
    (hφ : HasStrictFDerivAt φ (L : P →L[ℝ] G) p) (hh : AnalyticAt ℝ h (φ p))
    (idem : ∀ u, π (π u) = π u) (hΛ : HasFDerivAt (fun u ↦ Λ (h (φ u))) π p) {σ : P →L[ℝ] ℝ}
    (σπ : ∀ u, σ (π u) = 0) {e : P} (πe : π e = 0) (σe : σ e = 1) {K : Set ℝ}
    (zeros : ∀ᶠ u in 𝓝 p, h (φ u) = 0 ↔ π u = 0 ∧ σ u ∈ K) (zero : h (φ p) = 0)
    (acc : AccPt (σ p) (𝓟 K)) : K ∈ 𝓝 (σ p) := by
  have : CompleteSpace G :=
    (L.symm.isUniformEmbedding.isUniformInducing.completeSpace_congr L.symm.surjective).mpr ‹_›
  have hp : π p = 0 := (zeros.self_of_nhds.mp zero).1
  have chain := Λ.hasStrictFDerivAt.comp p (hh.hasStrictFDerivAt.comp p hφ)
  have same := chain.hasFDerivAt.unique hΛ
  have strict : HasStrictFDerivAt (fun u ↦ Λ (h (φ u))) π p := chain.congr_fderiv same
  obtain ⟨c, ac, c_zero, dc, hc⟩ := analyticZeros_curve hh zero idem (M := L.symm) (Λ := Λ)
    (fun v ↦ by simpa using DFunLike.congr_fun same (L.symm v)) πe
  -- the curve in the smooth coordinates
  let γ (t : ℝ) : P := hφ.localInverse φ L p (c t)
  have γ_zero : γ 0 = p := (congrArg _ c_zero).trans hφ.localInverse_apply_image
  have dγ : HasStrictDerivAt γ e 0 := by
    have inverse := hφ.to_localInverse
    rw [← c_zero] at inverse
    exact (inverse.comp_hasStrictDerivAt 0 dc).congr_deriv (L.symm_apply_apply e)
  have right : ∀ᶠ t in 𝓝 0, φ (γ t) = c t := by
    have inverse := hφ.eventually_right_inverse
    rw [← c_zero] at inverse
    exact dc.hasDerivAt.continuousAt.eventually inverse
  have lim : Tendsto γ (𝓝 0) (𝓝 p) := by
    simpa only [γ_zero] using dγ.hasDerivAt.continuousAt.tendsto
  have proj : Tendsto (fun t ↦ γ t - π (γ t)) (𝓝 0) (𝓝 p) := by
    simpa [hp] using lim.sub ((π.continuous.tendsto p).comp lim)
  have key : ∀ᶠ t in 𝓝 0, h (c t) = 0 ↔ σ (γ t) ∈ K := by
    filter_upwards [hc, right, lim.eventually zeros, proj.eventually zeros,
      lim.eventually (analyticZeros_retract strict idem hp)] with t h₁ h₂ h₃ h₄ h₅
    rw [h₂] at h₃ h₅
    refine ⟨fun h₀ ↦ (h₃.mp h₀).2, fun mem ↦ h₃.mpr ⟨h₅ h₁ (h₄.mpr ⟨?_, ?_⟩), mem⟩⟩
    · rw [map_sub, idem, sub_self]
    · rwa [map_sub, σπ, sub_zero]
  have deriv : HasStrictDerivAt (fun t ↦ σ (γ t)) 1 0 :=
    (σ.hasStrictFDerivAt.comp_hasStrictDerivAt 0 dγ).congr_deriv σe
  have := analyticZeros_dichotomy (hh.comp_of_eq ac c_zero) deriv key (by rwa [γ_zero])
  rwa [γ_zero] at this

end Projection

/-- **Zero sets of analytic maps.** Let `φ` be a smooth change of coordinates near the point
`(s₀, 0, z₀)` of `ℝ × W × T`, and let `h` be a real analytic map near the image of this point with
values in a finite-dimensional space. Suppose that for all `(s, w, z)` near `(s₀, 0, z₀)` the
equation `h (φ (s, w, z)) = 0` holds if and only if `w = 0` and `s ∈ K`, and that the derivative of
`h ∘ φ` at `(s₀, 0, z₀)` is injective on the vectors `(0, w, 0)`. If `s₀` is an accumulation point
of `K`, then `K` is a neighborhood of `s₀`.

The map `φ` is only assumed to have an invertible strict derivative at `(s₀, 0, z₀)`. -/
theorem mem_nhds_of_analytic_zeros {W T G H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {φ : ℝ × W × T → G} {s₀ : ℝ} {z₀ : T} {L : (ℝ × W × T) ≃L[ℝ] G}
    (hφ : HasStrictFDerivAt φ (L : ℝ × W × T →L[ℝ] G) (s₀, 0, z₀)) {h : G → H}
    (hh : AnalyticAt ℝ h (φ (s₀, 0, z₀))) {K : Set ℝ}
    (zeros : ∀ᶠ u in 𝓝 ((s₀, 0, z₀) : ℝ × W × T), h (φ u) = 0 ↔ u.2.1 = 0 ∧ u.1 ∈ K)
    (inj : ∀ w, fderiv ℝ (fun u ↦ h (φ u)) (s₀, 0, z₀) (0, w, 0) = 0 → w = 0)
    (acc : AccPt s₀ (𝓟 K)) : K ∈ 𝓝 s₀ := by
  set p : ℝ × W × T := (s₀, 0, z₀)
  have hf : HasFDerivAt (fun u ↦ h (φ u)) (fderiv ℝ (fun u ↦ h (φ u)) p) p :=
    (hh.differentiableAt.comp p hφ.hasFDerivAt.differentiableAt).hasFDerivAt
  set D := fderiv ℝ (fun u ↦ h (φ u)) p
  -- the derivative vanishes on the vectors `(r, 0, z)`
  have on_line (r : ℝ) (z : T) :
      ∀ᶠ t : ℝ in 𝓝[≠] 0, h (φ (p + t • (r, 0, z))) = 0 ↔ s₀ + t * r ∈ K := by
    have cont : Tendsto (fun t : ℝ ↦ p + t • ((r, 0, z) : ℝ × W × T)) (𝓝[≠] 0) (𝓝 p) := by
      have : Continuous fun t : ℝ ↦ p + t • ((r, 0, z) : ℝ × W × T) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [cont.eventually zeros] with t ht
    rw [ht]
    simp [p]
  have shift : ∃ᶠ t : ℝ in 𝓝[≠] 0, s₀ + t ∈ K := by
    have map : map (fun t ↦ s₀ + t) (𝓝 0) = 𝓝 s₀ := by simp
    rw [accPt_iff_frequently, ← map, frequently_map] at acc
    rw [frequently_nhdsWithin_iff]
    exact acc.mono fun t ht ↦ ⟨ht.2, by simpa using ht.1⟩
  obtain ⟨zero, D_fst⟩ : h (φ p) = 0 ∧ D (1, 0, 0) = 0 := by
    refine analyticZeros_frequently hf ((shift.and_eventually (on_line 1 0)).mono ?_)
    rintro t ⟨ht, iff⟩
    exact iff.mpr (by rwa [mul_one])
  have D_snd (z : T) : D (0, 0, z) = 0 := by
    refine (analyticZeros_frequently hf ((on_line 0 z).mono fun t iff ↦ ?_).frequently).2
    exact iff.mpr (by simpa using (zeros.self_of_nhds.mp zero).2)
  -- a left inverse of the derivative on the vectors `(0, w, 0)`
  let ι : W →L[ℝ] ℝ × W × T := (ContinuousLinearMap.inr ℝ ℝ (W × T)).comp (.inl ℝ W T)
  have injective : Function.Injective (D.comp ι) := (injective_iff_map_eq_zero _).mpr inj
  have : FiniteDimensional ℝ W := .of_injective (D.comp ι).toLinearMap injective
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  obtain ⟨Λ, hΛ⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional injective
  let π : ℝ × W × T →L[ℝ] ℝ × W × T := ι.comp ((ContinuousLinearMap.fst ℝ W T).comp (.snd ℝ ℝ _))
  have π_apply (u : ℝ × W × T) : π u = (0, u.2.1, 0) := rfl
  have split (u : ℝ × W × T) : D u = D (ι u.2.1) := by
    have sum : u = u.1 • (1, 0, 0) + (0, 0, u.2.2) + ι u.2.1 := by
      rw [show ι u.2.1 = (0, u.2.1, 0) from rfl]
      simp
    conv_lhs => rw [sum]
    rw [map_add, map_add, map_smul, D_fst, D_snd, smul_zero, zero_add, zero_add]
  have deriv : HasFDerivAt (fun u ↦ (ι.comp Λ) (h (φ u))) π p := by
    refine ((ι.comp Λ).hasFDerivAt.comp p hf).congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
    change ι (Λ (D u)) = ι u.2.1
    rw [split]
    exact congrArg ι (hΛ _)
  exact analyticZeros_projection hφ hh (fun _ ↦ rfl) deriv (σ := .fst ℝ ℝ (W × T)) (fun _ ↦ rfl)
    (e := (1, 0, 0)) rfl rfl (by simpa [π_apply] using zeros) zero acc

end Resolution
