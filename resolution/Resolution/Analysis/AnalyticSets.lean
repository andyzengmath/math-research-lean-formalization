module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Regular points of real analytic sets

Let `h` be a real analytic map on a finite-dimensional space, and let `q` be a zero of `h`. In every
neighborhood of `q` there is a zero of `h` near which the set of the zeros of `h` is an embedded
submanifold (`exists_chart_of_analyticAt`): an analytic change of coordinates takes it to a linear
subspace. In other words, the regular points of a real analytic set are dense in it. This is an
elementary part of the theorem that real analytic sets have Whitney stratifications.

The proof is by induction on the dimension. If `h` vanishes near `q`, then `q` is such a point.
Otherwise some derivative of `h` does not vanish at some zero of `h` near `q`. Let `n + 1` be the
smallest order of such a derivative. The derivative of order `n` vanishes at all zeros of `h` near
`q`, and its derivative is not zero at one of them, `x`. So there is an analytic function `g` that
vanishes at the zeros of `h` and has a nonzero derivative at `x`. By the inverse function theorem
the zeros of `g` near `x` are an analytic hypersurface, and the assertion for the restriction of `h`
to this hypersurface is known.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Resolution

/-- If the analytic map `h` does not vanish near its zero `q`, then in every neighborhood `U` of `q`
there is a zero `x` of `h` with the following property: an analytic function `g` vanishes at the
zeros of `h` near `x` and has a nonzero derivative at `x`. -/
private theorem analyticSets_function {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {h : G → H} {q : G}
    (hh : AnalyticAt ℝ h q) (zero : h q = 0) (ne : ¬ ∀ᶠ v in 𝓝 q, h v = 0) {U : Set G}
    (hU : U ∈ 𝓝 q) :
    ∃ x, U ∈ 𝓝 x ∧ h x = 0 ∧ AnalyticAt ℝ h x ∧ ∃ (g : G → ℝ) (e : G), AnalyticAt ℝ g x ∧
      (∀ᶠ v in 𝓝 x, h v = 0 → g v = 0) ∧ fderiv ℝ g x e = 1 := by
  obtain ⟨W, sub, op, hq⟩ := mem_nhds_iff.mp (inter_mem hU hh.eventually_analyticAt)
  have an : AnalyticOnNhd ℝ h W := fun v hv ↦ (sub hv).2
  by_contra! none
  -- all derivatives of `h` vanish at the zeros of `h` near `q`
  have all (n : ℕ) : ∀ x ∈ W, h x = 0 → iteratedFDeriv ℝ n h x = 0 := by
    induction n with
    | zero =>
      intro x _ hx
      ext m
      simpa using hx
    | succ n ih =>
      intro x hx h₀
      have ax := an.iteratedFDeriv_of_isOpen op n x hx
      by_contra ne
      have ne' : fderiv ℝ (iteratedFDeriv ℝ n h) x ≠ 0 := by
        rw [← norm_ne_zero_iff, norm_fderiv_iteratedFDeriv]
        exact norm_ne_zero_iff.mpr ne
      obtain ⟨e, he⟩ := ContinuousLinearMap.exists_ne_zero ne'
      obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℝ) he
      refine none x (mem_of_superset (op.mem_nhds hx) fun v hv ↦ (sub hv).1) h₀ (sub hx).2
        (fun v ↦ f (iteratedFDeriv ℝ n h v)) e ((f.analyticAt _).comp ax) ?_ ?_
      · filter_upwards [op.mem_nhds hx] with v hv hv₀
        rw [ih v hv hv₀, map_zero]
      · exact (DFunLike.congr_fun
          (f.hasFDerivAt.comp x ax.differentiableAt.hasFDerivAt).fderiv e).trans hf
  obtain ⟨p, r, hp⟩ := hh
  refine ne (mem_of_superset (Metric.eball_mem_nhds q hp.r_pos) fun v hv ↦ ?_)
  have sum := hp.hasSum_iteratedFDeriv (y := v - q) (by simpa [eDist_eq_eNorm_sub] using hv)
  simp only [all _ q hq zero, add_sub_cancel] at sum
  exact sum.unique (by simp)

/-- Let `g` be an analytic function with `g x = 0` whose derivative at `x` is not zero. In every
neighborhood of `x` there are analytic coordinates with values in the product of the kernel of this
derivative and the real line such that the last coordinate is `g`. -/
private theorem analyticSets_hypersurface {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {g : G → ℝ} {x e : G} (hg : AnalyticAt ℝ g x) (zero : g x = 0)
    (he : fderiv ℝ g x e = 1) {U : Set G} (hU : U ∈ 𝓝 x) :
    ∃ ψ : OpenPartialHomeomorph G ((fderiv ℝ g x).ker × ℝ), x ∈ ψ.source ∧ ψ.source ⊆ U ∧
      ψ x = 0 ∧ AnalyticOnNhd ℝ ψ ψ.source ∧ AnalyticOnNhd ℝ ψ.symm ψ.target ∧
        ∀ v, (ψ v).2 = g v := by
  set D := fderiv ℝ g x
  let π : G →L[ℝ] D.ker :=
    (ContinuousLinearMap.id ℝ G - D.smulRight e).codRestrict D.ker fun v ↦ by simp [he]
  let A : G ≃L[ℝ] D.ker × ℝ := .ofContinuousLinearMap (π.prod D)
    (D.ker.subtypeL.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight e))
    (ContinuousLinearMap.ext fun ⟨⟨y, hy⟩, t⟩ ↦ by
      have hy : D y = 0 := hy
      refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [π, hy, he])
    (ContinuousLinearMap.ext fun v ↦ by simp [π])
  let f (v : G) : D.ker × ℝ := (π (v - x), g v)
  have af : AnalyticAt ℝ f x :=
    ((π.analyticAt _).comp (analyticAt_id.sub analyticAt_const)).prod hg
  have df : HasStrictFDerivAt f (A : G →L[ℝ] D.ker × ℝ) x :=
    (π.hasStrictFDerivAt.comp x ((hasStrictFDerivAt_id x).sub_const x)).prodMk
      hg.hasStrictFDerivAt
  let R := df.toOpenPartialHomeomorph f
  have hx : x ∈ R.source := df.mem_toOpenPartialHomeomorph_source
  have aR : AnalyticAt ℝ R.symm (f x) := R.analyticAt_symm' hx af df.hasFDerivAt.fderiv
  have near : ∀ᶠ v in 𝓝 x, v ∈ U ∧ AnalyticAt ℝ f v ∧ AnalyticAt ℝ R.symm (f v) :=
    .and hU (af.eventually_analyticAt.and (af.continuousAt.eventually aR.eventually_analyticAt))
  obtain ⟨W, sub, op, hW⟩ := mem_nhds_iff.mp near
  refine ⟨R.restrOpen W op, ⟨hx, hW⟩, fun v hv ↦ (sub hv.2).1, Prod.ext ?_ zero,
    fun v hv ↦ (sub hv.2).2.1, fun y hy ↦ ?_, fun _ ↦ rfl⟩
  · change π (x - x) = 0
    rw [sub_self, map_zero]
  · have hy' : y ∈ R.target ∧ R.symm y ∈ W := by simpa using hy
    have := (sub hy'.2).2.2
    rwa [show f (R.symm y) = y from R.right_inv hy'.1] at this

/-- The theorem below for spaces of a dimension less than `d`. -/
private theorem analyticSets_induction (d : ℕ) {G H : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [FiniteDimensional ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (lt : Module.finrank ℝ G < d) {h : G → H} {q : G} (hh : AnalyticAt ℝ h q)
    (zero : h q = 0) {U : Set G} (hU : U ∈ 𝓝 q) :
    ∃ (G' : Type) (_ : NormedAddCommGroup G') (_ : NormedSpace ℝ G')
      (φ : OpenPartialHomeomorph G G') (L : Submodule ℝ G'),
      φ.source ⊆ U ∧ (∃ x ∈ φ.source, h x = 0) ∧ AnalyticOnNhd ℝ φ φ.source ∧
        AnalyticOnNhd ℝ φ.symm φ.target ∧ ∀ v ∈ φ.source, h v = 0 ↔ φ v ∈ L := by
  induction d generalizing G with
  | zero => exact absurd lt (Nat.not_lt_zero _)
  | succ d ih =>
    by_cases ne : ∀ᶠ v in 𝓝 q, h v = 0
    · obtain ⟨W, sub, op, hq⟩ := mem_nhds_iff.mp (inter_mem hU ne)
      exact ⟨G, _, _, .ofSet W op, ⊤, fun v hv ↦ (sub hv).1, ⟨q, hq, zero⟩,
        fun v _ ↦ analyticAt_id, fun v _ ↦ analyticAt_id,
        fun v hv ↦ iff_of_true (sub hv).2 trivial⟩
    obtain ⟨x, hU', hx, ax, g, e, hg, hgh, he⟩ := analyticSets_function hh zero ne hU
    have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
    obtain ⟨ψ, mem, sub, ψx, aψ, aψ', snd⟩ :=
      analyticSets_hypersurface hg (hgh.self_of_nhds hx) he (inter_mem hU' hgh)
    -- the restriction of `h` to the hypersurface `g = 0` in the coordinates `ψ`
    let i (y : (fderiv ℝ g x).ker) : (fderiv ℝ g x).ker × ℝ := (y, 0)
    have ai (y : (fderiv ℝ g x).ker) : AnalyticAt ℝ i y := analyticAt_id.prod analyticAt_const
    have target : i 0 ∈ ψ.target := by
      rw [show i 0 = ψ x from ψx.symm]
      exact ψ.map_source mem
    have back : ψ.symm (i 0) = x := (congrArg ψ.symm ψx.symm).trans (ψ.left_inv mem)
    have small : Module.finrank ℝ (fderiv ℝ g x).ker < d := by
      refine (Submodule.finrank_lt fun top ↦ ?_).trans_le (Nat.lt_succ_iff.mp lt)
      have : e ∈ (fderiv ℝ g x).ker := top ▸ trivial
      exact one_ne_zero (he.symm.trans this)
    obtain ⟨G', _, _, φ, L, sub', ⟨y, hy, hy₀⟩, aφ, aφ', iff⟩ :=
      ih small (h := fun y ↦ h (ψ.symm (i y))) (q := 0)
        (AnalyticAt.comp_of_eq ax ((aψ' _ target).comp (ai 0)) back) (by rw [back, hx])
        ((ai 0).continuousAt.preimage_mem_nhds (ψ.open_target.mem_nhds target))
    have hy' : i y ∈ ψ.target := sub' hy
    refine ⟨G' × ℝ, _, _, ψ.trans (φ.prod (.refl ℝ)), L.prod ⊥, fun v hv ↦ (sub hv.1).1,
      ⟨ψ.symm (i y), ⟨ψ.map_target hy', ?_⟩, hy₀⟩, fun v hv ↦ ?_, fun t ht ↦ ?_, fun v hv ↦ ?_⟩
    · change ψ (ψ.symm (i y)) ∈ (φ.prod (.refl ℝ)).source
      rw [ψ.right_inv hy']
      exact ⟨hy, trivial⟩
    · exact AnalyticAt.comp (g := φ.prod (.refl ℝ))
        (((aφ _ hv.2.1).comp analyticAt_fst).prod analyticAt_snd) (aψ v hv.1)
    · exact AnalyticAt.comp (g := ψ.symm) (aψ' _ ht.2)
        (((aφ' _ ht.1.1).comp analyticAt_fst).prod analyticAt_snd)
    · change _ ↔ φ (ψ v).1 ∈ L ∧ (ψ v).2 = 0
      have key (h₀ : (ψ v).2 = 0) : h (ψ.symm (i (ψ v).1)) = h v := by
        rw [show i (ψ v).1 = ψ v from Prod.ext rfl h₀.symm, ψ.left_inv hv.1]
      refine ⟨fun hv₀ ↦ ?_, fun ⟨hL, h₀⟩ ↦ (key h₀).symm.trans ((iff _ hv.2.1).mpr hL)⟩
      have h₀ := (snd v).trans ((sub hv.1).2 hv₀)
      exact ⟨(iff _ hv.2.1).mp ((key h₀).trans hv₀), h₀⟩

/-- **Regular points of real analytic sets.** Let `h` be a real analytic map near a point `q` of a
finite-dimensional space, and let `h q = 0`. In every neighborhood `U` of `q` there is an open set,
the source of `φ`, that contains a zero of `h`, and on this set an analytic change of coordinates
`φ` with an analytic inverse that takes the zeros of `h` to a linear subspace `L`. So near this zero
the set of the zeros of `h` is an analytic submanifold. -/
theorem exists_chart_of_analyticAt {G H : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] {h : G → H}
    {q : G} (hh : AnalyticAt ℝ h q) (zero : h q = 0) {U : Set G} (hU : U ∈ 𝓝 q) :
    ∃ (G' : Type) (_ : NormedAddCommGroup G') (_ : NormedSpace ℝ G')
      (φ : OpenPartialHomeomorph G G') (L : Submodule ℝ G'),
      φ.source ⊆ U ∧ (∃ x ∈ φ.source, h x = 0) ∧ AnalyticOnNhd ℝ φ φ.source ∧
        AnalyticOnNhd ℝ φ.symm φ.target ∧ ∀ v ∈ φ.source, h v = 0 ↔ φ v ∈ L :=
  analyticSets_induction _ (Nat.lt_succ_self _) hh zero hU

end Resolution
