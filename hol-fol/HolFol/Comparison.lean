module

public import HolFol.Morphism
public import HolFol.Adapted
import HolFol.Components

/-!
# Comparison of adapted resolutions

Let `p : 𝓦 → 𝓜` and `p' : 𝓦' → 𝓜` be adapted resolutions of the same `L∞`-algebroid, with structures
of `L∞`-algebroids on `𝓦` and `𝓦'` for which `p` and `p'` are strict morphisms. Then there is an
`L∞`-morphism `F : 𝓦 → 𝓦'` over `𝓜`, and every such morphism is a quasi-isomorphism. These are the
existence of comparisons and the last statement in Theorem `thm:adapted-independence`. We also prove
that an adapted resolution is a quasi-isomorphism.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] [IsScalarTower k A W]
variable {W' : Type*} [AddCommGroup W'] [Module k W'] [Module A W'] [IsScalarTower k A W']
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]

/-- The linear map `f` is a quasi-isomorphism of dg modules: a map of complexes which is injective
and surjective on cohomology in every degree. -/
structure IsQuasiIso (𝓦 : DGModule 𝓐 W) (𝓦' : DGModule 𝓐 W') (f : W →ₗ[k] W') : Prop where
  map_mem : ∀ i, ∀ x ∈ 𝓦.gr i, f x ∈ 𝓦'.gr i
  map_d : ∀ x, f (𝓦.d x) = 𝓦'.d (f x)
  injective : ∀ i, ∀ x ∈ 𝓦.gr i, 𝓦.d x = 0 → ∀ y' ∈ 𝓦'.gr (i - 1), f x = 𝓦'.d y' →
    ∃ y ∈ 𝓦.gr (i - 1), 𝓦.d y = x
  surjective : ∀ i, ∀ x' ∈ 𝓦'.gr i, 𝓦'.d x' = 0 →
    ∃ x ∈ 𝓦.gr i, 𝓦.d x = 0 ∧ ∃ y' ∈ 𝓦'.gr (i - 1), x' = f x + 𝓦'.d y'

/-- A surjective map of dg modules whose kernel is acyclic for a finite filtration is a
quasi-isomorphism. -/
theorem IsAcyclicKernel.isQuasiIso {𝓦 : DGModule 𝓐 W} {𝓜 : DGModule 𝓐 M} {p : W →ₗ[A] M}
    (hp : ∀ i, ∀ x ∈ 𝓦.gr i, p x ∈ 𝓜.gr i) (hp' : Function.Surjective p)
    (hd : ∀ x, p (𝓦.d x) = 𝓜.d (p x)) {𝓝 : FilModule 𝓐 W} (h𝓝 : IsAcyclicKernel 𝓦 p 𝓝) :
    IsQuasiIso 𝓦 𝓜 (p.restrictScalars k) := by
  obtain ⟨K, hK⟩ := h𝓝.finite
  refine ⟨hp, hd, fun i x hx hdx y' hy' hxy ↦ ?_, fun i x' hx' hdx' ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := exists_mem_gr_of_surjective hp hp' _ _ hy'
    have hdy : 𝓦.d y ∈ 𝓦.gr i := by simpa using 𝓦.d_mem hy
    have hker : x - 𝓦.d y ∈ 𝓝.gr i := h𝓝.mem_gr.2 ⟨sub_mem hx hdy, by
      rw [map_sub, hd, sub_eq_zero]; exact hxy⟩
    obtain ⟨z, hz, hdz⟩ := h𝓝.acyclic.exists_d_eq hK hker (by
      rw [h𝓝.d_eq, map_sub, hdx, 𝓦.d_d, sub_zero])
    refine ⟨y + z, add_mem hy (h𝓝.mem_gr.1 hz).1, ?_⟩
    rw [h𝓝.d_eq] at hdz
    rw [map_add, hdz, add_sub_cancel]
  · obtain ⟨x, hx, rfl⟩ := exists_mem_gr_of_surjective hp hp' _ _ hx'
    have hker : 𝓦.d x ∈ 𝓝.gr (i + 1) := h𝓝.mem_gr.2 ⟨𝓦.d_mem hx, by rw [hd]; exact hdx'⟩
    obtain ⟨n, hn, hdn⟩ := h𝓝.acyclic.exists_d_eq hK hker (by rw [h𝓝.d_eq, 𝓦.d_d])
    rw [add_sub_cancel_right] at hn
    rw [h𝓝.d_eq] at hdn
    refine ⟨x - n, sub_mem hx (h𝓝.mem_gr.1 hn).1, by rw [map_sub, hdn, sub_self], 0,
      zero_mem _, ?_⟩
    rw [map_zero, add_zero, LinearMap.restrictScalars_apply, map_sub, (h𝓝.mem_gr.1 hn).2, sub_zero]

omit [IsScalarTower k A W] [IsScalarTower k A W'] [IsScalarTower k A M] in
/-- If `p' ∘ f` and `p'` are quasi-isomorphisms, then so is `f`. -/
theorem IsQuasiIso.of_comp {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
    {p : W →ₗ[k] M} {p' : W' →ₗ[k] M} (hp : IsQuasiIso 𝓦 𝓜 p) (hp' : IsQuasiIso 𝓦' 𝓜 p')
    {f : W →ₗ[k] W'} (hf : ∀ i, ∀ x ∈ 𝓦.gr i, f x ∈ 𝓦'.gr i) (hd : ∀ x, f (𝓦.d x) = 𝓦'.d (f x))
    (h : ∀ x, p' (f x) = p x) : IsQuasiIso 𝓦 𝓦' f := by
  refine ⟨hf, hd, fun i x hx hdx y' hy' hxy ↦ ?_, fun i x' hx' hdx' ↦ ?_⟩
  · exact hp.injective i x hx hdx (p' y') (hp'.map_mem _ _ hy') (by
      rw [← h, hxy, hp'.map_d])
  · obtain ⟨x, hx, hdx, m, hm, hxm⟩ := hp.surjective i (p' x') (hp'.map_mem _ _ hx') (by
      rw [← hp'.map_d, hdx', map_zero])
    obtain ⟨y, hy, hdy⟩ := hp'.injective i (x' - f x) (sub_mem hx' (hf i x hx)) (by
      rw [map_sub, hdx', ← hd, hdx, map_zero, sub_zero]) m hm (by
      rw [map_sub, h, hxm, add_sub_cancel_left])
    exact ⟨x, hx, hdx, y, hy, by rw [hdy, add_sub_cancel]⟩

omit [IsScalarTower k A W] [IsScalarTower k A W'] in
/-- The first Taylor coefficient of an `L∞`-morphism commutes with the differentials. -/
theorem LInfHom.map_d_letter [Algebra ℚ k] {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'}
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    (F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid) (x : W) :
    (F.F ∘ₗ ι 𝓦.gr) (𝓦.d x) = 𝓦'.d ((F.F ∘ₗ ι 𝓦.gr) x) := by
  induction x using Decomposition.inductionOn 𝓦.gr with
  | zero => simp only [map_zero]
  | homogeneous x =>
    have h := F.map_q₁ x.2
    rw [hs, hs'] at h
    exact h.symm
  | add x y hx hy => simp only [map_add, hx, hy]

section Adapted

variable {A₀ : Type*} [CommRing A₀] [Algebra k A₀] [Algebra A₀ A] [IsScalarTower k A₀ A]
variable [Module A₀ W] [IsScalarTower A₀ A W] [Module A₀ W'] [IsScalarTower A₀ A W']
variable [Module A₀ M] [IsScalarTower A₀ A M]
variable {V V' L₀ L₀' : Type*} [AddCommGroup V] [Module A₀ V] [AddCommGroup V'] [Module A₀ V']
variable [AddCommGroup L₀] [Module A₀ L₀] [AddCommGroup L₀'] [Module A₀ L₀']

/-- An adapted resolution is a quasi-isomorphism. -/
theorem AdaptedResolution.isQuasiIso (h : 𝓐.IsFormAlgebra A₀) {t : ℤ} {𝓦 : DGModule 𝓐 W}
    {𝓜 : DGModule 𝓐 M} (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓜) :
    IsQuasiIso 𝓦 𝓜 (R.p.restrictScalars k) := by
  obtain ⟨𝓝, h𝓝⟩ := R.exists_isAcyclicKernel h
  exact h𝓝.isQuasiIso R.p_mem R.p_surjective R.p_d

/-- **Existence of comparisons** (Theorem `thm:adapted-independence`). Between two adapted
resolutions of the same `L∞`-algebroid, with structures for which the resolutions are strict
morphisms, there is an `L∞`-morphism `F` with `p' F₁ = p` and `p' F_n = 0` for `n ≥ 2`. For every
such morphism, `F₁` is a quasi-isomorphism. -/
theorem AdaptedResolution.exists_comparison [Algebra ℚ k] (h : 𝓐.IsFormAlgebra A₀) {t t' : ℤ}
    {𝓦 : DGModule 𝓐 W} {𝓦' : DGModule 𝓐 W'} {𝓜 : DGModule 𝓐 M}
    (R : AdaptedResolution A₀ V L₀ t 𝓦 𝓜) (R' : AdaptedResolution A₀ V' L₀' t' 𝓦' 𝓜)
    {s : LInfAlgebroid 𝓦.toGrModule} (hs : ∀ x, s.q (ι 𝓦.gr x) = 𝓦.d x)
    {s' : LInfAlgebroid 𝓦'.toGrModule} (hs' : ∀ x, s'.q (ι 𝓦'.gr x) = 𝓦'.d x)
    {ℓ : LInfAlgebroid 𝓜.toGrModule}
    (hp : IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid R.p)
    (hp' : IsStrictHom s'.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid R'.p) :
    (∃ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      ∀ c, R'.p (F.F c) = R.p (letter 𝓦.gr c)) ∧
    ∀ F : LInfHom s.toPreLInfAlgebroid s'.toPreLInfAlgebroid,
      (∀ c, R'.p (F.F c) = R.p (letter 𝓦.gr c)) →
        IsQuasiIso 𝓦 𝓦' (F.F ∘ₗ ι 𝓦.gr) := by
  refine ⟨?_, fun F hF ↦ ?_⟩
  · obtain ⟨𝓑, h𝓑⟩ := R.exists_bounded_dualBasis h
    obtain ⟨𝓝, h𝓝⟩ := R'.exists_isAcyclicKernel h
    exact LInfHom.exists_lift h.isNonneg 𝓑 h𝓑 hs hs' hp' R'.p_surjective h𝓝 hp.toLInfHom
  · refine (R.isQuasiIso h).of_comp (R'.isQuasiIso h) (fun i x hx ↦ ?_) (F.map_d_letter hs hs')
      fun x ↦ ?_
    · have := F.isHomog_F i _ (ι_mem_gr hx)
      rwa [add_zero] at this
    · exact (hF (ι 𝓦.gr x)).trans (by rw [letter_ι]; rfl)

end Adapted

end HolFol
