module

public import Resolution.Quadratic.TwistedBasic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.GroupTheory.Perm.Basic

/-!
# The total space of the bundle `ℝ² ⊕ L` over the circle

The circle is the set of the complex numbers `z` of absolute value one. The Möbius line bundle `L`
is the subbundle of the trivial bundle `S¹ × ℂ` whose fibre over `z = exp(2πiθ)` is the real line
`ℝ exp(πiθ) = {w | w² = t² z for a real t}`. So the total space of `ℝ² ⊕ L` is the set
`moebiusTotal` in `ℂ × ℝ × ℝ × ℂ`. The map

`moebiusMap (θ, y₁, y₂, y₃) = (exp(2πiθ), y₁, y₂, y₃ exp(πiθ))`

from `ℝ × ℝ³` is linear on the fibres. This file shows that it presents `moebiusTotal` as the
quotient of `ℝ × ℝ³` by the deck transformation, together with its smooth functions: the image of
the map is `moebiusTotal`, its fibres are the orbits of the deck transformation, it has smooth local
sections, and the smooth functions on an open subset of `moebiusTotal` correspond to the invariant
smooth functions on the preimage.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

/-- The deck transformation as a permutation of the covering. -/
def deckEquiv : Equiv.Perm (ℝ × Coord 3) where
  toFun := deck
  invFun x := (x.1 - 1, twist *ᵥ x.2)
  left_inv x := by simp [deck, twist_mul_twist]
  right_inv x := by simp [deck, twist_mul_twist]

/-- The map `(θ, y₁, y₂, y₃) ↦ (exp(2πiθ), y₁, y₂, y₃ exp(πiθ))` to the total space. -/
def moebiusMap (x : ℝ × Coord 3) : ℂ × ℝ × ℝ × ℂ :=
  (Complex.exp ((2 * Real.pi * x.1 : ℝ) * Complex.I), x.2 0, x.2 1,
    (x.2 2 : ℂ) * Complex.exp ((Real.pi * x.1 : ℝ) * Complex.I))

/-- The total space of the bundle `ℝ² ⊕ L` over the circle: the points `(z, y₁, y₂, w)` with
`|z| = 1` and `w` in the line of all `w` with `w² = t² z` for a real number `t`. -/
def moebiusTotal : Set (ℂ × ℝ × ℝ × ℂ) :=
  {v | ‖v.1‖ = 1 ∧ ∃ t : ℝ, v.2.2.2 ^ 2 = (t : ℂ) ^ 2 * v.1}

/-- The square of `exp(πiθ)` is `exp(2πiθ)`. -/
private theorem twistedBundle_sq (θ : ℝ) : Complex.exp ((Real.pi * θ : ℝ) * Complex.I) ^ 2 =
    Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The numbers whose square is `t² exp(2πiθ)` for a real `t` form the line `ℝ exp(πiθ)`. -/
private theorem twistedBundle_line {w : ℂ} {t θ : ℝ}
    (h : w ^ 2 = (t : ℂ) ^ 2 * Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)) :
    ∃ s : ℝ, w = s * Complex.exp ((Real.pi * θ : ℝ) * Complex.I) := by
  rw [← twistedBundle_sq, ← mul_pow, sq_eq_sq_iff_eq_or_eq_neg] at h
  obtain h | h := h
  · exact ⟨t, h⟩
  · exact ⟨-t, by rw [h, Complex.ofReal_neg, neg_mul]⟩

/-- Near every point of the circle the parameter `θ` of `exp(2πiθ)` can be chosen smoothly. -/
private theorem twistedBundle_angle (θ₀ : ℝ) :
    ∃ Θ : ℂ → ℝ, SmoothNear Θ (Complex.exp ((2 * Real.pi * θ₀ : ℝ) * Complex.I)) ∧
      Θ (Complex.exp ((2 * Real.pi * θ₀ : ℝ) * Complex.I)) = θ₀ ∧
      ∀ z : ℂ, ‖z‖ = 1 → Complex.exp ((2 * Real.pi * Θ z : ℝ) * Complex.I) = z := by
  set c := Complex.exp ((2 * Real.pi * θ₀ : ℝ) * Complex.I) with hc
  have ne : c ≠ 0 := Complex.exp_ne_zero _
  have norm : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨fun z ↦ θ₀ + (Complex.log (z / c)).im / (2 * Real.pi), ?_, ?_, fun z hz ↦ ?_⟩
  · have near : ∀ᶠ z in 𝓝 c, z / c ∈ Complex.slitPlane := by
      refine (continuous_id.div_const c).continuousAt.eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds ?_)
      simp [ne, Complex.one_mem_slitPlane]
    filter_upwards [near] with z hz
    have log : ContDiffAt ℝ ∞ Complex.log (z / c) :=
      (Complex.contDiffAt_log hz).restrict_scalars ℝ
    exact contDiffAt_const.add ((Complex.imCLM.contDiff.contDiffAt.comp z
      (log.comp z (contDiffAt_id.div_const c))).div_const _)
  · simp [ne]
  · have polar := Complex.norm_mul_exp_arg_mul_I (z / c)
    rw [norm_div, hz, norm, div_one, Complex.ofReal_one, one_mul] at polar
    rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.log_im, Complex.ofReal_add, add_mul,
      Complex.exp_add, polar, ← hc, mul_div_cancel₀ _ ne]

theorem range_moebiusMap : Set.range moebiusMap = moebiusTotal := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨Complex.norm_exp_ofReal_mul_I _, x.2 2, ?_⟩
    simp only [moebiusMap, mul_pow, twistedBundle_sq]
  · rintro ⟨z, r, s, w⟩ ⟨hz : ‖z‖ = 1, t, hw : w ^ 2 = (t : ℂ) ^ 2 * z⟩
    obtain ⟨Θ, -, -, hΘ⟩ := twistedBundle_angle 0
    obtain ⟨u, hu⟩ := twistedBundle_line (θ := Θ z) (by rwa [hΘ z hz])
    exact ⟨(Θ z, ![r, s, u]), Prod.ext (hΘ z hz) (Prod.ext rfl (Prod.ext rfl hu.symm))⟩

theorem contDiff_moebiusMap : ContDiff ℝ ∞ moebiusMap := by
  have cast : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  unfold moebiusMap
  fun_prop

/-- The map to the total space is invariant under the deck transformation. -/
private theorem twistedBundle_deck (x : ℝ × Coord 3) : moebiusMap (deck x) = moebiusMap x := by
  have half : Complex.exp ((Real.pi * (x.1 + 1) : ℝ) * Complex.I) =
      -Complex.exp ((Real.pi * x.1 : ℝ) * Complex.I) := by
    rw [mul_add, mul_one, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  simp only [moebiusMap, ← twistedBundle_sq, deck, twist_mulVec, half]
  simp

/-- A property that is invariant under the deck transformation is invariant under its powers. -/
private theorem twistedBundle_zpow {p : ℝ × Coord 3 → Prop} (h : ∀ x, p (deck x) ↔ p x) (k : ℤ)
    {x : ℝ × Coord 3} (hx : p x) : p ((deckEquiv ^ k) x) :=
  ((deckEquiv.bijOn (s := {x | p x}) (t := {x | p x}) h).perm_zpow k).mapsTo hx

/-- The powers of the deck transformation are translations in the first component. -/
private theorem twistedBundle_zpow_fst (k : ℤ) (x : ℝ × Coord 3) :
    ((deckEquiv ^ k) x).1 = x.1 + k := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp [deckEquiv, deck, add_assoc, add_comm (1 : ℝ)]
  | pred k ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    simp [deckEquiv, sub_eq_add_neg, add_assoc, add_comm (-1 : ℝ)]

/-- The map to the total space is injective on the fibres of the bundle. -/
private theorem twistedBundle_fibre {x x' : ℝ × Coord 3} (h : x.1 = x'.1)
    (e : moebiusMap x = moebiusMap x') : x = x' := by
  simp only [moebiusMap, h, Prod.mk.injEq, mul_eq_mul_right_iff, Complex.exp_ne_zero, or_false,
    Complex.ofReal_inj, true_and] at e
  refine Prod.ext h (funext fun i ↦ ?_)
  fin_cases i
  exacts [e.1, e.2.1, e.2.2]

/-- The fibres of the map to the total space are the orbits of the deck transformation. -/
theorem moebiusMap_eq_iff (x x' : ℝ × Coord 3) :
    moebiusMap x = moebiusMap x' ↔ ∃ k : ℤ, x' = (deckEquiv ^ k) x := by
  have invariant (k : ℤ) : moebiusMap x = moebiusMap ((deckEquiv ^ k) x) :=
    twistedBundle_zpow (p := fun z ↦ moebiusMap x = moebiusMap z)
      (fun z ↦ by rw [twistedBundle_deck]) k rfl
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrArg Prod.fst h).symm
    have shift : x'.1 = x.1 + k := by
      have im := congrArg Complex.im hk
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      simpa [mul_add, mul_comm (k : ℝ)] using im
    exact ⟨k, twistedBundle_fibre (shift.trans (twistedBundle_zpow_fst k x).symm)
      (h.symm.trans (invariant k))⟩
  · rintro ⟨k, rfl⟩
    exact invariant k

/-- Near every point of the total space the map from the covering has a smooth section. -/
theorem exists_section_moebiusMap (x : ℝ × Coord 3) :
    ∃ ρ : ℂ × ℝ × ℝ × ℂ → ℝ × Coord 3, SmoothNear ρ (moebiusMap x) ∧ ρ (moebiusMap x) = x ∧
      ∀ᶠ v in 𝓝 (moebiusMap x), v ∈ moebiusTotal → moebiusMap (ρ v) = v := by
  obtain ⟨Θ, smooth, center, angle⟩ := twistedBundle_angle x.1
  let e (θ : ℝ) : ℂ := Complex.exp ((Real.pi * θ : ℝ) * Complex.I)
  have cancel (s θ : ℝ) : (s * e θ * e (-θ)).re = s := by
    simp [e, mul_assoc, ← Complex.exp_add]
  refine ⟨fun v ↦ (Θ v.1, ![v.2.1, v.2.2.1, (v.2.2.2 * e (-Θ v.1)).re]), ?_, ?_,
    .of_forall fun v hv ↦ ?_⟩
  · have first : SmoothNear (fun v : ℂ × ℝ × ℝ × ℂ ↦ Θ v.1) (moebiusMap x) :=
      SmoothNear.comp (q := Prod.fst) smooth (.of_contDiff contDiff_fst)
    have cast : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have he : ContDiff ℝ ∞ e := by fun_prop
    refine first.prodMk (SmoothNear.pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact .of_contDiff contDiff_snd.fst
    · exact .of_contDiff contDiff_snd.snd.fst
    · filter_upwards [first] with v hv
      exact Complex.reCLM.contDiff.contDiffAt.comp v
        (contDiff_snd.snd.snd.contDiffAt.mul (he.contDiffAt.comp v hv.neg))
  · refine Prod.ext center (funext fun i ↦ ?_)
    fin_cases i
    · rfl
    · rfl
    · change (x.2 2 * e x.1 * e (-Θ (Complex.exp _))).re = x.2 2
      rw [center, cancel]
  · obtain ⟨hz, t, hw⟩ := hv
    obtain ⟨s, hs⟩ := twistedBundle_line (θ := Θ v.1) (by rwa [angle v.1 hz])
    refine Prod.ext (angle v.1 hz) (Prod.ext rfl (Prod.ext rfl ?_))
    change ((v.2.2.2 * e (-Θ v.1)).re : ℂ) * e (Θ v.1) = v.2.2.2
    rw [hs, cancel]

/-- Let `U` be the preimage of an open subset of the total space. The functions on `U` that are
smooth and invariant under the deck transformation are the functions that near every point come from
a smooth function on `ℂ × ℝ × ℝ × ℂ`, that is, from smooth functions on the open subset. -/
theorem smooth_and_invariant_iff {U : Opens (ℝ × Coord 3)} (hU : ∀ x, deck x ∈ U ↔ x ∈ U)
    (f : ℝ × Coord 3 → ℝ) :
    ((∀ x ∈ U, SmoothNear f x) ∧ ∀ x ∈ U, f (deck x) = f x) ↔
      ∀ x ∈ U, ∃ G : ℂ × ℝ × ℝ × ℂ → ℝ, SmoothNear G (moebiusMap x) ∧
        ∀ᶠ v in 𝓝 (moebiusMap x), ∀ x' : ℝ × Coord 3, moebiusMap x' = v → f x' = G v := by
  constructor
  · rintro ⟨smooth, invariant⟩ x hx
    obtain ⟨ρ, sρ, center, lift⟩ := exists_section_moebiusMap x
    have mem : ∀ᶠ v in 𝓝 (moebiusMap x), ρ v ∈ U :=
      sρ.contDiffAt.continuousAt.eventually_mem (U.isOpen.mem_nhds (by rwa [center]))
    refine ⟨fun v ↦ f (ρ v), SmoothNear.comp (by rw [center]; exact smooth x hx) sρ, ?_⟩
    filter_upwards [lift, mem] with v hv hρ x' hx'
    obtain ⟨k, rfl⟩ := (moebiusMap_eq_iff (ρ v) x').mp
      ((hv (range_moebiusMap ▸ ⟨x', hx'⟩)).trans hx'.symm)
    refine (twistedBundle_zpow (p := fun z ↦ z ∈ U ∧ f z = f (ρ v)) (fun z ↦ ?_) k ⟨hρ, rfl⟩).2
    rw [hU]
    exact and_congr_right fun hz ↦ by rw [invariant z hz]
  · refine fun h ↦ ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨G, sG, hG⟩ := h x hx
    · refine (SmoothNear.comp sG (.of_contDiff contDiff_moebiusMap)).congr ?_
      filter_upwards [contDiff_moebiusMap.continuous.continuousAt.eventually hG] with z hz
      exact hz z rfl
    · have at_x := hG.self_of_nhds
      exact (at_x _ (twistedBundle_deck x)).trans (at_x x rfl).symm

end Resolution
