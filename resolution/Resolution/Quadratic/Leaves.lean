module

public import Resolution.Analysis.Leaves
public import Resolution.Quadratic.Foliation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The leaves of a quadratic-orbit family

Let `f = B ξ` be the covector of a smooth family `B` of symmetric bilinear forms on `ℝⁿ`. The
parameter and the value of the quadratic form are constant on the leaves of the quadratic-orbit
module (`eq_of_mem_leaf_quadraticModule`), and every point where `f` vanishes is a leaf
(`leaf_quadraticModule_eq_singleton`).

Where `f` does not vanish, the values of the fields of the module are the kernel of `f`
(`mem_span_quadraticField_iff`), which is the tangent space of the level set of the form in the
fibre. Hence the leaf through such a point is its connected component in the part `f ≠ 0` of the
level set (`leaf_quadraticModule_eq_connectedComponentIn`). Example 9.4 of the paper contains these
statements for the forms `x² + y² + a(s) z²`. They hold for all smooth families of quadratic forms.
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Set Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {n : ℕ}
  {B : Matrix (Fin n) (Fin n) (smoothOn V)}

/-! ### The values of the sections -/

/-- Where the component `fₖ` of the covector `f = B ξ` does not vanish, a vertical vector in the
kernel of `f` is a combination of the fields `Xₖᵢ`. -/
theorem eq_sum_quadraticField {x : E × Coord n} {k : Fin n} (hk : value (gradient B k) x ≠ 0)
    {v : E × Coord n} (h₁ : v.1 = 0) (h₂ : ∑ i, v.2 i * value (gradient B i) x = 0) :
    v = ∑ i, (v.2 i / value (gradient B k) x) • quadraticField B k i x := by
  refine Prod.ext (by simp [quadraticField, Prod.fst_sum, h₁]) (_root_.funext fun j ↦ ?_)
  have zero : ∑ i, v.2 i / value (gradient B k) x * value (gradient B i) x = 0 := by
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, h₂, zero_div]
  simp [quadraticField, Prod.snd_sum, mul_sub, zero, hk, Pi.single_apply]

/-- Where the covector `f = B ξ` is nonzero, the values of the fields `Xᵢⱼ` span its kernel in the
space of the vertical vectors (Example 9.4). -/
theorem mem_span_quadraticField_iff {x : E × Coord n} {k : Fin n}
    (hk : value (gradient B k) x ≠ 0) (v : E × Coord n) :
    v ∈ Submodule.span ℝ (range fun a : Fin n × Fin n ↦ quadraticField B a.1 a.2 x) ↔
      v.1 = 0 ∧ ∑ i, v.2 i * value (gradient B i) x = 0 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem v h =>
      obtain ⟨a, rfl⟩ := h
      refine ⟨rfl, ?_⟩
      simp [quadraticField, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
      ring
    | zero => simp
    | add v w _ _ hv hw =>
      exact ⟨by simp [hv.1, hw.1], by simp [add_mul, Finset.sum_add_distrib, hv.2, hw.2]⟩
    | smul t v _ hv => exact ⟨by simp [hv.1], by simp [mul_assoc, ← Finset.mul_sum, hv.2]⟩
  · rintro ⟨h₁, h₂⟩
    rw [eq_sum_quadraticField hk h₁ h₂]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, i), rfl⟩)

/-- The values of a section of the module of a family of quadratic forms are combinations of the
values of the fields `Xᵢⱼ`. -/
theorem FieldModule.IsSectionOn.mem_span_quadraticField {U : Set (E × Coord n)}
    {Y : E × Coord n → E × Coord n} (hY : (quadraticModule B).IsSectionOn U Y) {x : E × Coord n}
    (hx : x ∈ U) :
    Y x ∈ Submodule.span ℝ (range fun a : Fin n × Fin n ↦ quadraticField B a.1 a.2 x) := by
  obtain ⟨f, -, eq⟩ := mem_generated_iff.mp (hY.mem x hx)
  rw [eq.self_of_nhds]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨finProdFinEquiv.symm i, rfl⟩)

/-- The fields `Xᵢⱼ` are sections of the module over the tube. -/
theorem isSectionOn_quadraticField (B : Matrix (Fin n) (Fin n) (smoothOn V)) (i j : Fin n) :
    (quadraticModule B).IsSectionOn {x | x.1 ∈ V} (quadraticField B i j) where
  smooth x hx := smoothNear_quadraticField i j ⟨x.1, hx⟩ x.2
  mem _ _ := Submodule.subset_span
    ⟨finProdFinEquiv (i, j), by simp only [Equiv.symm_apply_apply]⟩

/-- A linear map that vanishes on the values of the fields `Xᵢⱼ` at a point vanishes on the values
of all sections. -/
private theorem leaves_map_eq_zero {G : Type} [AddCommGroup G] [Module ℝ G]
    {U : Set (E × Coord n)} {Y : E × Coord n → E × Coord n}
    (hY : (quadraticModule B).IsSectionOn U Y) {x : E × Coord n} (hx : x ∈ U)
    (φ : E × Coord n →ₗ[ℝ] G) (zero : ∀ i j, φ (quadraticField B i j x) = 0) : φ (Y x) = 0 := by
  have le : Submodule.span ℝ (range fun a : Fin n × Fin n ↦ quadraticField B a.1 a.2 x) ≤
      LinearMap.ker φ := Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact zero _ _)
  exact le (hY.mem_span_quadraticField hx)

/-! ### The parameter and the quadratic form on a leaf -/

/-- **The parameter and the quadratic form are constant on the leaves.** -/
theorem eq_of_mem_leaf_quadraticModule (sym : B.IsSymm) {s : V} {y : Coord n} {q : E × Coord n}
    (hq : q ∈ leaf (quadraticModule B) {x | x.1 ∈ V} ((s : E), y)) :
    q.1 = s ∧ value (quadraticForm B) q = value (quadraticForm B) ((s : E), y) := by
  constructor
  · refine eq_of_mem_leaf_of_fderiv_eq_zero (g := Prod.fst) (fun x _ ↦ differentiableAt_fst)
      (fun Y hY x hx ↦ ?_) hq
    rw [fderiv_fst]
    exact leaves_map_eq_zero hY hx (LinearMap.fst ℝ E (Coord n)) fun _ _ ↦ rfl
  · exact eq_of_mem_leaf_of_fderiv_eq_zero
      (fun x hx ↦ (hasFDerivAt_value _ ⟨x.1, hx⟩ x.2).differentiableAt)
      (fun Y hY x hx ↦ leaves_map_eq_zero hY hx (fderiv ℝ (value (quadraticForm B)) x).toLinearMap
        fun i j ↦ fderiv_quadraticForm sym i j ⟨x.1, hx⟩ x.2) hq

/-- **Point leaves.** A point where the covector `f = B ξ` vanishes is a leaf. -/
theorem leaf_quadraticModule_eq_singleton {s : V} {y : Coord n}
    (zero : ∀ i, value (gradient B i) ((s : E), y) = 0) :
    leaf (quadraticModule B) {x | x.1 ∈ V} ((s : E), y) = {((s : E), y)} :=
  leaf_eq_singleton fun Y hY ↦ leaves_map_eq_zero hY (x := ((s : E), y)) s.2 LinearMap.id
    fun i j ↦ by simp [quadraticField, zero]

/-- The **regular part of the level set** of the quadratic form `B(ξ, ξ)` that contains the point
`p`, in the fibre of `p`: the points `x` of the fibre where the form has the same value as at `p`
and where the covector `B ξ` does not vanish. -/
def regularLevel (B : Matrix (Fin n) (Fin n) (smoothOn V)) (p : E × Coord n) :
    Set (E × Coord n) :=
  {x | x.1 = p.1 ∧ value (quadraticForm B) x = value (quadraticForm B) p ∧
    ∃ i, value (gradient B i) x ≠ 0}

/-- The leaf through a point with `f ≠ 0` is contained in a connected component of the regular part
of a level set in the fibre. -/
theorem leaf_subset_connectedComponentIn (sym : B.IsSymm) {s : V} {y : Coord n}
    (reg : ∃ i, value (gradient B i) ((s : E), y) ≠ 0) :
    leaf (quadraticModule B) {x | x.1 ∈ V} ((s : E), y) ⊆
      connectedComponentIn (regularLevel B ((s : E), y)) ((s : E), y) := by
  refine (isPreconnected_leaf _ _ _).subset_connectedComponentIn (mem_leaf_self _ _ _)
    fun q hq ↦ ?_
  obtain ⟨h₁, h₂⟩ := eq_of_mem_leaf_quadraticModule sym hq
  refine ⟨h₁, h₂, ?_⟩
  by_contra! zero
  -- otherwise `q` is a leaf, and it contains the given point
  obtain ⟨t, η⟩ := q
  obtain rfl : t = s := h₁
  have point := leaf_quadraticModule_eq_singleton zero
  rw [leaf_eq_of_mem hq] at point
  have same := point.le (mem_leaf_self _ _ _)
  obtain ⟨i, hi⟩ := reg
  exact hi (same ▸ zero i)

/-! ### The regular leaves -/

/-- There is a smooth function on the real line that is equal to `u⁻¹` for `|u| ≥ δ`. -/
private theorem leaves_exists_inv {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∀ u, δ ≤ |u| → χ u = u⁻¹ := by
  have pos (u : ℝ) : 0 < u ^ 2 + Real.smoothTransition (1 - u ^ 2 / δ ^ 2) := by
    obtain rfl | hu := eq_or_ne u 0
    · simp
    · have := Real.smoothTransition.nonneg (1 - u ^ 2 / δ ^ 2)
      positivity
  refine ⟨fun u ↦ u / (u ^ 2 + Real.smoothTransition (1 - u ^ 2 / δ ^ 2)),
    contDiff_id.div ((contDiff_id.pow 2).add (Real.smoothTransition.contDiff.comp (by fun_prop)))
      fun u ↦ (pos u).ne', fun u hu ↦ ?_⟩
  have ge : 1 ≤ u ^ 2 / δ ^ 2 := by
    rw [one_le_div (by positivity), ← sq_abs u]
    exact pow_le_pow_left₀ hδ.le hu 2
  have ne : u ≠ 0 := abs_pos.mp (hδ.trans_le hu)
  simp only [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ge), add_zero]
  field_simp

/-- The coordinates of the fibre over `s`, where the coordinate with the number `k` is replaced by
the value of the quadratic form. -/
private def levelMap (B : Matrix (Fin n) (Fin n) (smoothOn V)) (s : V) (k : Fin n)
    (η : Coord n) : Coord n :=
  η + (value (quadraticForm B) ((s : E), η) - η k) • Pi.single k 1

private theorem levelMap_apply (s : V) (k : Fin n) (η : Coord n) :
    levelMap B s k η k = value (quadraticForm B) ((s : E), η) := by
  simp [levelMap]

/-- The derivative of `levelMap` at a point where the component `fₖ` of the covector `f = B ξ` does
not vanish is invertible. -/
private theorem exists_hasStrictFDerivAt_levelMap (sym : B.IsSymm) (s : V) {k : Fin n}
    {η : Coord n} (hk : value (gradient B k) ((s : E), η) ≠ 0) :
    ∃ L : Coord n ≃L[ℝ] Coord n,
      HasStrictFDerivAt (levelMap B s k) (L : Coord n →L[ℝ] Coord n) η ∧
        ∀ v, L v = v + (2 * ∑ i, v i * value (gradient B i) ((s : E), η) - v k) •
          Pi.single k 1 := by
  have form : ContDiffAt ℝ ∞ (fun η ↦ value (quadraticForm B) ((s : E), η)) η :=
    (smoothNear_value (quadraticForm B) s η).contDiffAt.comp η
      (contDiffAt_const.prodMk contDiffAt_id)
  have smooth : ContDiffAt ℝ ∞ (levelMap B s k) η :=
    contDiffAt_id.add ((form.sub (by fun_prop)).smul contDiffAt_const)
  have inner : HasFDerivAt (fun η : Coord n ↦ ((s : E), η)) (.inr ℝ E (Coord n)) η :=
    (hasFDerivAt_const (s : E) η).prodMk (hasFDerivAt_id η)
  have outer := (smoothNear_value (quadraticForm B) s η).differentiableAt
  have der := (hasFDerivAt_id η).fun_add (((outer.hasFDerivAt.comp η inner).fun_sub
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).hasFDerivAt).smul_const
      (Pi.single k 1 : Coord n))
  have value (v : Coord n) : fderiv ℝ (levelMap B s k) η v =
      v + (2 * ∑ i, v i * value (gradient B i) ((s : E), η) - v k) • Pi.single k 1 := by
    rw [← fderiv_value_quadraticForm sym s η v]
    exact DFunLike.congr_fun der.fderiv v
  have inj : Function.Injective (fderiv ℝ (levelMap B s k) η : Coord n →ₗ[ℝ] Coord n) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
    have hv : v + (2 * ∑ i, v i * Resolution.value (gradient B i) ((s : E), η) - v k) •
        (Pi.single k 1 : Coord n) = 0 := (value v).symm.trans hv
    have other {i : Fin n} (hi : i ≠ k) : v i = 0 := by simpa [hi] using congrFun hv i
    have sum : ∑ i, v i * Resolution.value (gradient B i) ((s : E), η) =
        v k * Resolution.value (gradient B k) ((s : E), η) :=
      Finset.sum_eq_single k (fun i _ hi ↦ by rw [other hi, zero_mul]) (by simp)
    have last := congrFun hv k
    simp only [sum, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
      Pi.zero_apply, add_sub_cancel, mul_eq_zero, OfNat.ofNat_ne_zero, hk, or_false,
      false_or] at last
    funext i
    obtain rfl | hi := eq_or_ne i k
    · exact last
    · exact other hi
  refine ⟨(LinearEquiv.ofInjectiveEndo _ inj).toContinuousLinearEquiv, ?_, value⟩
  exact smooth.hasStrictFDerivAt_fderiv (by simp)

/-- Let `w` be a vector. There is a section of the module whose value at the points with `|fₖ| ≥ δ`
is the vector of the kernel of `f` that differs from `w` in the component with the number `k`
only. -/
private theorem leaves_exists_section (B : Matrix (Fin n) (Fin n) (smoothOn V)) {k : Fin n}
    (w : Coord n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y, (quadraticModule B).IsSectionOn {x | x.1 ∈ V} Y ∧
      ∀ (s : V) (η v : Coord n), δ ≤ |value (gradient B k) ((s : E), η)| →
        (∀ j, j ≠ k → v j = w j) → ∑ i, v i * value (gradient B i) ((s : E), η) = 0 →
          Y ((s : E), η) = (0, v) := by
  obtain ⟨χ, smooth, inv⟩ := leaves_exists_inv hδ
  refine ⟨fun x ↦ χ (value (gradient B k) x) • ∑ j, w j • quadraticField B k j x,
    .smul (.sum _ fun j ↦ (isSectionOn_quadraticField B k j).smul fun _ _ ↦ .const _)
      fun x hx ↦ ?_, fun s η v bound other kernel ↦ ?_⟩
  · filter_upwards [smoothNear_value (gradient B k) ⟨x.1, hx⟩ x.2] with z hz
    exact smooth.contDiffAt.comp z hz
  · beta_reduce
    rw [eq_sum_quadraticField (abs_pos.mp (hδ.trans_le bound)) (v := (0, v)) rfl kernel,
      inv _ bound, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain rfl | hj := eq_or_ne j k
    · simp [quadraticField]
    · rw [← other j hj, smul_smul, ← div_eq_inv_mul]

/-- Near a point where `f` does not vanish, the points on the level set of the form in the fibre are
reached along integral curves of sections of the module. -/
private theorem leaves_eventually_flowsTo (sym : B.IsSymm) {s : V} {y : Coord n}
    (reg : ∃ i, value (gradient B i) ((s : E), y) ≠ 0) :
    ∀ᶠ η in 𝓝 y, value (quadraticForm B) ((s : E), η) = value (quadraticForm B) ((s : E), y) →
      FlowsTo (quadraticModule B) {x | x.1 ∈ V} ((s : E), y) ((s : E), η) := by
  obtain ⟨k, hk⟩ := reg
  obtain ⟨L, hL, -⟩ := exists_hasStrictFDerivAt_levelMap sym s hk
  let e := hL.toOpenPartialHomeomorph (levelMap B s k)
  have source : y ∈ e.source := hL.mem_toOpenPartialHomeomorph_source
  have left {η : Coord n} (h : η ∈ e.source) : e.symm (levelMap B s k η) = η := e.left_inv h
  -- the component `fₖ` is bounded away from zero near `y`
  have cont : ContinuousAt (fun η ↦ value (gradient B k) ((s : E), η)) y :=
    ((smoothNear_value (gradient B k) s y).contDiffAt.continuousAt).comp (by fun_prop)
  have lower : ∀ᶠ η in 𝓝 y, |value (gradient B k) ((s : E), y)| / 2 <
      |value (gradient B k) ((s : E), η)| :=
    cont.abs.eventually_const_lt (half_lt_self (abs_pos.mpr hk))
  have hδ : 0 < |value (gradient B k) ((s : E), y)| / 2 := half_pos (abs_pos.mpr hk)
  generalize |value (gradient B k) ((s : E), y)| / 2 = δ at lower hδ
  obtain ⟨r, hr, ball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((e.open_target.eventually_mem (e.map_source source)).and
      ((e.tendsto_symm source).eventually lower))
  filter_upwards [e.open_source.mem_nhds source,
    hL.continuousAt.eventually (Metric.ball_mem_nhds _ hr)] with η hη close eq
  -- the preimage of a segment
  obtain ⟨w, hw⟩ : ∃ w, w = levelMap B s k η - levelMap B s k y := ⟨_, rfl⟩
  have zero : w k = 0 := by rw [hw, Pi.sub_apply, levelMap_apply, levelMap_apply, eq, sub_self]
  obtain ⟨Y, hY, field⟩ := leaves_exists_section B w hδ
  refine ⟨Y, fun t ↦ ((s : E), e.symm (levelMap B s k y + t • w)), 1, hY, zero_le_one,
    fun _ _ ↦ s.2, fun t ht ↦ ?_, ?_, ?_⟩
  · have mem : levelMap B s k y + t • w ∈ Metric.ball (levelMap B s k y) r := by
      rw [hw]
      exact (convex_ball _ r).add_smul_sub_mem (Metric.mem_ball_self hr) close ht
    obtain ⟨target, bound⟩ := ball _ mem
    obtain ⟨L', hL', apply⟩ := exists_hasStrictFDerivAt_levelMap sym s
      (abs_pos.mp (hδ.trans bound))
    have line : HasDerivAt (fun t : ℝ ↦ levelMap B s k y + t • w) w t := by
      simpa using ((hasDerivAt_id t).smul_const w).const_add (levelMap B s k y)
    have curve := (e.hasFDerivAt_symm target hL'.hasFDerivAt).comp_hasDerivAt t line
    have solution := apply (L'.symm w)
    rw [L'.apply_symm_apply] at solution
    have velocity := field s _ (L'.symm w) bound.le
      (fun j hj ↦ by simpa [hj] using (congrFun solution j).symm)
      (by simpa [zero] using (congrFun solution k).symm)
    exact (((hasDerivAt_const t (s : E)).prodMk curve).congr_deriv velocity.symm).hasDerivWithinAt
  · simp [left source]
  · simp [hw, left hη]

/-- **The regular leaves of a quadratic-orbit family.** Let `B` be a smooth family of symmetric
bilinear forms on `ℝⁿ`. The leaf of the quadratic-orbit module through a point where the covector
`f = B ξ` does not vanish is the connected component of this point in the regular part `f ≠ 0` of
the level set of the form in the fibre. -/
theorem leaf_quadraticModule_eq_connectedComponentIn (sym : B.IsSymm) {s : V} {y : Coord n}
    (reg : ∃ i, value (gradient B i) ((s : E), y) ≠ 0) :
    leaf (quadraticModule B) {x | x.1 ∈ V} ((s : E), y) =
      connectedComponentIn (regularLevel B ((s : E), y)) ((s : E), y) := by
  refine (leaf_subset_connectedComponentIn sym reg).antisymm fun q hq ↦ ?_
  have mem : ((s : E), y) ∈ regularLevel B ((s : E), y) := ⟨rfl, rfl, reg⟩
  -- the leaves are open in the level set, and the component is connected
  refine isPreconnected_connectedComponentIn.induction₂
    (fun p q ↦ q ∈ leaf (quadraticModule B) {x | x.1 ∈ V} p) (fun p hp ↦ ?_)
    (fun _ _ _ _ _ _ ↦ .trans _ _ _) (fun _ _ _ _ ↦ .symm _ _) (mem_connectedComponentIn mem) hq
  obtain ⟨h₁, h₂, h₃⟩ := connectedComponentIn_subset _ _ hp
  obtain ⟨t, η⟩ := p
  obtain rfl : t = s := h₁
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.eventually (leaves_eventually_flowsTo sym h₃)),
    self_mem_nhdsWithin] with q near hq
  obtain ⟨e₁, e₂, -⟩ := connectedComponentIn_subset _ _ hq
  obtain ⟨t, ξ⟩ := q
  obtain rfl : t = s := e₁
  exact (near (e₂.trans h₂.symm)).mem_leaf

end Resolution
