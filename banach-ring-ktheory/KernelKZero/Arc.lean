module

public import KernelKZero.FlatCover
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Closed arcs of a circle

Let `S¹ = ℝ ⧸ ℤ T` with `T > 0`, and let `a < b < a + T`. The image of the interval `[a, b]` is a
closed arc `Z` of the circle, here `arc T a b`. These arcs are the closed connected subsets of the
circle which have more than one point and are different from the circle (`exists_eq_arc_iff`).

* The interior of `Z` is the image of `(a, b)`, its boundary consists of the two points `[a]` and
  `[b]`, and the complement of the interior is the arc `arc T b (a + T)` (`interior_arc`,
  `frontier_arc`, `compl_interior_arc`).
* There is a smooth function `g` on the circle with `g([x]) = x` for all `x ∈ [a, b]`
  (`exists_arcCoordinate`). So every smooth function of `x ∈ [a, b]` is the restriction of a smooth
  function on the circle.
* A smooth function on the circle, or a family of kernels, is flat on `Z` if and only if it vanishes
  on `Z`, because `Z` is contained in the closure of its interior
  (`mem_flatFunctionIdeal_iff_eq_zero`, `mem_flatKernels_iff_eq_zero`).
-/

@[expose] public section

open Filter HUnital KernelJets Set SmoothKernels Topology
open scoped ContDiff

namespace KernelKZero

section Geometry

variable {T a b : ℝ}

/-- The image of the interval `[a, b]` in the circle `ℝ ⧸ ℤ T`. For `a < b < a + T` it is a closed
arc which is neither a point nor the circle. Every such arc has this form (`exists_eq_arc_iff`). -/
def arc (T a b : ℝ) : Set (AddCircle T) := (fun x : ℝ ↦ (x : AddCircle T)) '' Icc a b

theorem coe_mem_arc {x : ℝ} (hx : x ∈ Icc a b) : (x : AddCircle T) ∈ arc T a b := ⟨x, hx, rfl⟩

theorem isClosed_arc : IsClosed (arc T a b) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' T)).isClosed

/-- The complement of the image of `[a, b]` is the image of `(b, a + T)`. -/
theorem compl_arc [hT : Fact (0 < T)] (hab : a ≤ b) (hb : b < a + T) :
    (arc T a b)ᶜ = (fun x : ℝ ↦ (x : AddCircle T)) '' Ioo b (a + T) := by
  ext x
  constructor
  · intro hx
    have hy := (AddCircle.equivIco T a x).2
    have hyx : ((AddCircle.equivIco T a x : ℝ) : AddCircle T) = x := AddCircle.coe_equivIco
    exact ⟨_, ⟨not_le.1 fun h ↦ hx ⟨_, ⟨hy.1, h⟩, hyx⟩, hy.2⟩, hyx⟩
  · rintro ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := T) ⟨hz.1, hz.2.trans_lt hb⟩
      ⟨hab.trans hy.1.le, hy.2⟩).1 hzy
    exact (h ▸ hz.2).not_gt hy.1

theorem closure_image_Ioo (hab : a < b) :
    closure ((fun x : ℝ ↦ (x : AddCircle T)) '' Ioo a b) = arc T a b := by
  refine (closure_minimal (image_mono Ioo_subset_Icc_self) isClosed_arc).antisymm ?_
  rw [← closure_Ioo hab.ne]
  exact image_closure_subset_closure_image (AddCircle.continuous_mk' T)

/-- The complement of the interior of an arc is an arc. -/
theorem compl_interior_arc [Fact (0 < T)] (hab : a < b) (hb : b < a + T) :
    (interior (arc T a b))ᶜ = arc T b (a + T) := by
  rw [interior_eq_compl_closure_compl, compl_compl, compl_arc hab.le hb, closure_image_Ioo hb]

/-- The interior of the image of `[a, b]` is the image of `(a, b)`. -/
theorem interior_arc [Fact (0 < T)] (hab : a < b) (hb : b < a + T) :
    interior (arc T a b) = (fun x : ℝ ↦ (x : AddCircle T)) '' Ioo a b := by
  rw [← compl_compl (interior (arc T a b)), compl_interior_arc hab hb,
    compl_arc hb.le (by linarith)]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y - T, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    have h := AddCircle.coe_add_period T (y - T)
    rw [sub_add_cancel] at h
    exact h.symm
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y + T, ⟨by linarith [hy.1], by linarith [hy.2]⟩, AddCircle.coe_add_period T y⟩

/-- The two endpoints of an arc are different. -/
theorem coe_left_ne_coe_right [hT : Fact (0 < T)] (hab : a < b) (hb : b < a + T) :
    (a : AddCircle T) ≠ (b : AddCircle T) := fun h ↦
  hab.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := T)
    ⟨le_rfl, lt_add_of_pos_right a hT.out⟩ ⟨hab.le, hb⟩).1 h)

/-- The boundary of an arc consists of its two endpoints. -/
theorem frontier_arc [hT : Fact (0 < T)] (hab : a < b) (hb : b < a + T) :
    frontier (arc T a b) = {(a : AddCircle T), (b : AddCircle T)} := by
  rw [isClosed_arc.frontier_eq, interior_arc hab hb]
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    by_cases h₁ : y = a
    · exact .inl (by rw [h₁])
    by_cases h₂ : y = b
    · exact .inr (by rw [h₂]; rfl)
    exact (h ⟨y, ⟨lt_of_le_of_ne hy.1 (Ne.symm h₁), lt_of_le_of_ne hy.2 h₂⟩, rfl⟩).elim
  · rintro (rfl | rfl)
    · refine ⟨coe_mem_arc (left_mem_Icc.2 hab.le), ?_⟩
      rintro ⟨y, hy, h⟩
      exact hy.1.ne' ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := T)
        ⟨hy.1.le, hy.2.trans hb⟩ ⟨le_rfl, lt_add_of_pos_right a hT.out⟩).1 h)
    · refine ⟨coe_mem_arc (right_mem_Icc.2 hab.le), ?_⟩
      rintro ⟨y, hy, h⟩
      exact hy.2.ne ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := a) (p := T)
        ⟨hy.1.le, hy.2.trans hb⟩ ⟨hab.le, hb⟩).1 h)

/-- An arc is contained in the closure of its interior. -/
theorem arc_subset_closure_interior [Fact (0 < T)] (hab : a < b) (hb : b < a + T) :
    arc T a b ⊆ closure (interior (arc T a b)) := by
  rw [interior_arc hab hb, closure_image_Ioo hab]

/-- The sets `arc T a b` with `a < b < a + T` are the closed connected subsets of the circle which
have more than one point and are different from the circle. -/
theorem exists_eq_arc_iff [hT : Fact (0 < T)] {Z : Set (AddCircle T)} :
    (∃ a b : ℝ, a < b ∧ b < a + T ∧ Z = arc T a b) ↔
      IsClosed Z ∧ IsPreconnected Z ∧ Z.Nontrivial ∧ Z ≠ univ := by
  constructor
  · rintro ⟨a, b, hab, hb, rfl⟩
    refine ⟨isClosed_arc, isPreconnected_Icc.image _ (AddCircle.continuous_mk' T).continuousOn,
      ⟨a, coe_mem_arc (left_mem_Icc.2 hab.le), b, coe_mem_arc (right_mem_Icc.2 hab.le),
        coe_left_ne_coe_right hab hb⟩, ?_⟩
    rw [← nonempty_compl, compl_arc hab.le hb]
    exact (nonempty_Ioo.2 hb).image _
  rintro ⟨hZ, hc, hn, hu⟩
  obtain ⟨x₀, hx₀⟩ := (ne_univ_iff_exists_notMem Z).1 hu
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  -- the quotient map is a homeomorphism from `(c, c + T)` to the complement of the point `[c]`
  let e := AddCircle.openPartialHomeomorphCoe T c
  have hZe : Z ⊆ e.target := fun x hx h ↦ hx₀ (h ▸ hx)
  have hs : ContinuousOn e.symm Z := e.continuousOn_symm.mono hZe
  have h₁ : IsConnected (e.symm '' Z) := ⟨hn.nonempty.image _, hc.image _ hs⟩
  have h₂ : IsCompact (e.symm '' Z) := hZ.isCompact.image_of_continuousOn hs
  have h₃ := eq_Icc_of_connected_compact h₁ h₂
  set a := sInf (e.symm '' Z)
  set b := sSup (e.symm '' Z)
  have hZ' : Z = arc T a b := by
    rw [arc, ← h₃, image_image]
    refine (image_congr fun x hx ↦ ?_).trans (image_id Z) |>.symm
    exact e.right_inv (hZe hx)
  have hsub : Icc a b ⊆ Ioo c (c + T) := by
    rw [← h₃]
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_target (hZe hx)
  have hab : a ≤ b := by
    rw [← nonempty_Icc, ← h₃]
    exact h₁.nonempty
  have hne : a ≠ b := by
    intro h
    rw [hZ', h, arc, Icc_self, image_singleton] at hn
    exact not_nontrivial_singleton hn
  have ha := hsub (left_mem_Icc.2 hab)
  have hb := hsub (right_mem_Icc.2 hab)
  exact ⟨a, b, lt_of_le_of_ne hab hne, by linarith [ha.1, hb.2], hZ'⟩

end Geometry

section Coordinate

/-- Let `a ≤ b < a + T`. There is a smooth function `g` on the circle `ℝ ⧸ ℤ T` with `g([x]) = x`
for all `x ∈ [a, b]`. For the angle `θ = 2 π (x - m) / T` with `m = (a + b) / 2` this is
`x = m + (T / π) arctan (sin θ / (1 + cos θ))`. The denominator vanishes only at the point opposite
to `m`, which does not belong to the arc. So the function `g` is defined with the denominator
`1 + cos θ + η(cos θ)`, where `η` is a smooth function such that `η(cos θ)` vanishes on the arc and
is positive outside it. -/
theorem exists_arcCoordinate {T a b : ℝ} [hT : Fact (0 < T)] (hab : a ≤ b) (hb : b < a + T) :
    ∃ g : AddCircle T → ℝ, ContDiff ℝ ∞ (fun x : ℝ ↦ g x) ∧ ∀ x ∈ Icc a b, g x = x := by
  let w : ℝ := 2 * Real.pi / T
  have hw : 0 < w := div_pos Real.two_pi_pos hT.out
  have hwT : w * T = 2 * Real.pi := div_mul_cancel₀ _ hT.out.ne'
  let m : ℝ := (a + b) / 2
  let l : ℝ := w * ((b - a) / 2)
  have hl₀ : 0 ≤ l := mul_nonneg hw.le (by linarith)
  have hl : l < Real.pi := by
    have h : l < w * (T / 2) := mul_lt_mul_of_pos_left (by linarith) hw
    linarith
  have hl₁ : -1 < Real.cos l := by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hl₀ le_rfl hl
  let D (c : ℝ) : ℝ := 1 + c + expNegInvGlue (Real.cos l - c)
  have hD : ContDiff ℝ ∞ D := (contDiff_const.add contDiff_id).add
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
  have hD₀ (θ : ℝ) : D (Real.cos θ) ≠ 0 := by
    refine ne_of_gt ?_
    change 0 < 1 + Real.cos θ + expNegInvGlue (Real.cos l - Real.cos θ)
    rcases lt_or_ge (Real.cos θ) (Real.cos l) with h | h
    · linarith [expNegInvGlue.pos_of_pos (sub_pos.2 h), Real.neg_one_le_cos θ]
    · linarith [expNegInvGlue.nonneg (Real.cos l - Real.cos θ)]
  let θ (x : ℝ) : ℝ := w * (x - m)
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul (contDiff_id.sub contDiff_const)
  let G (x : ℝ) : ℝ := m + 2 / w * Real.arctan (Real.sin (θ x) / D (Real.cos (θ x)))
  have hG : ContDiff ℝ ∞ G := contDiff_const.add (contDiff_const.mul
    (((Real.contDiff_sin.comp hθ).div (hD.comp (Real.contDiff_cos.comp hθ)) fun x ↦
      hD₀ (θ x)).arctan))
  have hGT : Function.Periodic G T := by
    intro x
    have h : θ (x + T) = θ x + 2 * Real.pi := by
      rw [← hwT]
      ring
    simp only [G, h, Real.sin_add_two_pi, Real.cos_add_two_pi]
  refine ⟨hGT.lift, hG, fun x hx ↦ ?_⟩
  have h₀ : |θ x| ≤ l := by
    rw [abs_mul, abs_of_pos hw]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ?_) hw.le
    have h₁ : m = (a + b) / 2 := rfl
    constructor <;> linarith [hx.1, hx.2]
  have h₁ : Real.cos l ≤ Real.cos (θ x) := by
    rw [← Real.cos_abs (θ x)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hl.le h₀
  have h₂ : D (Real.cos (θ x)) = 1 + Real.cos (θ x) := by
    change 1 + Real.cos (θ x) + expNegInvGlue (Real.cos l - Real.cos (θ x)) = _
    rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h₁), add_zero]
  have h₃ : -(Real.pi / 2) < θ x / 2 ∧ θ x / 2 < Real.pi / 2 := by
    constructor <;> linarith [abs_le.1 (h₀.trans hl.le), (abs_le.1 h₀).1, (abs_le.1 h₀).2]
  have h₄ : Real.sin (θ x) / (1 + Real.cos (θ x)) = Real.tan (θ x / 2) := by
    have h₅ : Real.cos (θ x / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo h₃).ne'
    have h₆ : θ x = 2 * (θ x / 2) := by ring
    rw [Real.tan_eq_sin_div_cos]
    conv_lhs => rw [h₆, Real.sin_two_mul, Real.cos_two_mul]
    field_simp
    ring
  change m + 2 / w * Real.arctan (Real.sin (θ x) / D (Real.cos (θ x))) = x
  rw [h₂, h₄, Real.arctan_tan h₃.1 h₃.2]
  have h₅ : 2 / w * (θ x / 2) = x - m := by
    change 2 / w * (w * (x - m) / 2) = x - m
    field_simp
  rw [h₅]
  ring

end Coordinate

section Flat

/-- A smooth function which vanishes on a set is flat on the closure of its interior. -/
theorem isFlatOn_closure_interior {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → G} {A : Set V} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x ∈ A, f x = 0) : IsFlatOn f (closure (interior A)) := by
  refine isFlatOn_closure hf fun j x hx ↦ ?_
  have h₁ : f =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y hy using h y hy
  rw [(h₁.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]

variable {B : Type*} [NormedAddCommGroup B] {Γ : AddSubgroup B} {C : Set (B ⧸ Γ)}

theorem preimage_mk_subset_closure_interior (hC : C ⊆ closure (interior C)) :
    {b : B | (b : B ⧸ Γ) ∈ C} ⊆ closure (interior {b : B | (b : B ⧸ Γ) ∈ C}) := by
  have h₁ : interior {b : B | (b : B ⧸ Γ) ∈ C} = {b : B | (b : B ⧸ Γ) ∈ interior C} :=
    (QuotientAddGroup.isOpenMap_coe.preimage_interior_eq_interior_preimage
      QuotientAddGroup.continuous_mk C).symm
  have h₂ : closure {b : B | (b : B ⧸ Γ) ∈ interior C} =
      {b : B | (b : B ⧸ Γ) ∈ closure (interior C)} :=
    (QuotientAddGroup.isOpenMap_coe.preimage_closure_eq_closure_preimage
      QuotientAddGroup.continuous_mk (interior C)).symm
  rw [h₁, h₂]
  exact fun b hb ↦ hC hb

/-- Let `Γ` be a subgroup of `ℝ`. If a subset `C` of `ℝ ⧸ Γ` is contained in the closure of its
interior, then a smooth function on `ℝ ⧸ Γ` is flat on `C` if and only if it vanishes on `C`. An
example is the arc `arc T a b` with `a < b < a + T`, see `arc_subset_closure_interior`. -/
theorem mem_flatFunctionIdeal_iff_eq_zero {Γ : AddSubgroup ℝ} {C : Set (ℝ ⧸ Γ)}
    (hC : C ⊆ closure (interior C)) {f : smoothFunctions Γ} :
    f ∈ flatFunctionIdeal Γ C ↔ ∀ x ∈ C, f.1 x = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h ↦ ⟨f.2, ?_⟩⟩
  · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact h.2.eq_zero (x := b) hx
  · exact (isFlatOn_closure_interior f.2 (A := {x : ℝ | (x : ℝ ⧸ Γ) ∈ C}) fun x hx ↦ h x hx).mono
      (preimage_mk_subset_closure_interior hC)

/-- Let `Γ` be a subgroup of a real normed space `B` of finite dimension. If a subset `C` of `B ⧸ Γ`
is contained in the closure of its interior, then a family of kernels over `B ⧸ Γ` is flat on `C` if
and only if it vanishes on `C`. An example is the arc `arc T a b` with `a < b < a + T`, see
`arc_subset_closure_interior`. -/
theorem mem_flatKernels_iff_eq_zero [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (hC : C ⊆ closure (interior C)) {K : kernelFamilies Γ} :
    K ∈ flatKernels Γ C ↔ ∀ x ∈ C, ∀ z, K.1 (x, z) = 0 := by
  refine ⟨fun h x hx z ↦ ?_, fun h ↦ mem_flatKernels.2 ?_⟩
  · obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact (mem_flatKernels.1 h).eq_zero (x := (b, z)) ⟨hx, mem_univ z⟩
  · refine (isFlatOn_closure_interior K.2.1 (A := {b : B | (b : B ⧸ Γ) ∈ C} ×ˢ univ)
      fun p hp ↦ h _ hp.1 _).mono ?_
    rw [interior_prod_eq, interior_univ, closure_prod_eq, closure_univ]
    exact prod_mono_left (preimage_mk_subset_closure_interior hC)

end Flat

end KernelKZero
