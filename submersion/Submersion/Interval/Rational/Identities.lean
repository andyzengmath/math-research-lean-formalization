module

public import Submersion.Interval.Rational.Costs

/-!
# The real product and the two complex image conditions

The real factors multiply to the scalar quadratic. At the nonreal root
the first factor lands in the selected subspace and the second kills it.
-/

@[expose] public section

noncomputable section

namespace Submersion.Interval.Local.Rational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smul_pair (c : ℝ) (x y : E) : c • pair x y = pair (c • x) (c • y) := rfl

omit [InnerProductSpace ℝ E] in
theorem pair_zero {x y : E} (e : x = 0) (f : y = 0) : pair x y = 0 := by
  rw [e, f]
  rfl

namespace Factors

variable [FiniteDimensional ℝ E] {P : Twin E →ₗ[ℝ] Twin E}
  (h : Invariant P) {b r : ℝ} {v : E}

theorem product_on (p : 0 < b) (le : b ≤ 1) (t : ℝ)
    (u : ‖v‖ = 1) (e : diagonal P v = r • v) :
    (left h b).atReal b t ((right h b).atReal b t v) = (t^2+b^2) • v := by
  have ev := h.partner e
  have dual : High b (1-(1-r)) ↔ High b r := by rw [sub_sub_cancel]
  have z := h.range e u
  rcases bands p le z.1 z.2 with ⟨hr, hs, _⟩ | ⟨hr, hs, _⟩ | ⟨hr, hs, pr, ps⟩
  · obtain ⟨d, f⟩ := high h e hr
    have g := (low h ev hs (dual.mpr hr)).1
    simp only [f.real, d.real, g.real, map_add, map_smul, smul_zero, zero_add, add_zero]
    module
  · obtain ⟨d, f⟩ := low h e hr hs
    simp only [f.real, d.real, smul_zero, zero_add, add_zero]
  · obtain ⟨d, f⟩ := middle h e hr hs
    have g := (middle h ev hs (mt dual.mp hr)).1
    simp only [f.real, d.real, g.real, map_add, map_smul, smul_zero, zero_add, h.square e]
    match_scalars <;> field_simp <;> ring

theorem product (p : 0 < b) (le : b ≤ 1) (t : ℝ) (x : E) :
    (left h b).atReal b t ((right h b).atReal b t x) = (t^2+b^2) • x := by
  have eq : ((left h b).atReal b t).comp ((right h b).atReal b t) =
      (t^2+b^2) • (LinearMap.id : E →ₗ[ℝ] E) :=
    Modes.ext h.symmetric _ _ (fun _ _ u e ↦ product_on h p le t u e)
  exact LinearMap.congr_fun eq x

theorem image_on (p : 0 < b) (le : b ≤ 1)
    (u : ‖v‖ = 1) (e : diagonal P v = r • v) :
    P ((left h b).atRoot b (axis E v)) = (left h b).atRoot b (axis E v) := by
  have z := h.range e u
  rcases bands p le z.1 z.2 with ⟨hr, _, pr⟩ | ⟨hr, hs, _⟩ | ⟨hr, hs, pr, _⟩
  · have d := (high h e hr).1
    have eq : (left h b).atRoot b (axis E v) = r⁻¹ • P (axis E v) := by
      rw [Coeff.axis_root, d.base, d.slope, on_axis, e, smul_pair, inv_smul_smul₀ pr.ne',
        smul_smul, show b * (b*r)⁻¹ = r⁻¹ by field_simp]
    rw [eq, map_smul, h.idem]
  · have d := (low h e hr hs).1
    rw [Coeff.axis_root, d.base, d.slope, smul_zero, pair_zero rfl rfl, map_zero]
  · have d := (middle h e hr hs).1
    have eq : (left h b).atRoot b (axis E v) = (b/r) • turn E (P (axis E v)) := by
      rw [Coeff.axis_root, d.base, d.slope, on_axis, e, turn_apply, smul_pair,
        smul_smul, div_mul_cancel₀ b pr.ne', neg_smul, smul_neg]
    rw [eq, map_smul, h.rotate, h.idem]

theorem image (p : 0 < b) (le : b ≤ 1) (v : E) :
    P ((left h b).atRoot b (axis E v)) = (left h b).atRoot b (axis E v) := by
  let F := ((left h b).atRoot b).comp (axis E)
  have eq : P.comp F = F := Modes.ext h.symmetric _ _ (fun _ _ u e ↦ image_on h p le u e)
  exact LinearMap.congr_fun eq v

theorem kill_on (p : 0 < b) (le : b ≤ 1)
    (u : ‖v‖ = 1) (e : diagonal P v = r • v) :
    (right h b).atRoot b (P (axis E v)) = 0 := by
  rw [on_axis, e, Coeff.atRoot, coupled_apply]
  have ev := h.partner e
  have dual : High b (1-(1-r)) ↔ High b r := by rw [sub_sub_cancel]
  have z := h.range e u
  rcases bands p le z.1 z.2 with ⟨hr, hs, pr⟩ | ⟨hr, hs, ps⟩ | ⟨hr, hs, pr, ps⟩
  · have f := (high h e hr).2
    have g := (low h ev hs (dual.mpr hr)).2
    simp only [LinearMap.smul_apply, map_smul, f.base, f.slope, g.base, g.slope, smul_zero]
    apply pair_zero <;> match_scalars
    field_simp
    ring
  · have f := (low h e hr hs).2
    have g := (high h ev hs).2
    simp only [LinearMap.smul_apply, map_smul, f.base, f.slope, g.base, g.slope, h.square e,
      smul_zero]
    apply pair_zero <;> match_scalars
    field_simp
    ring
  · have f := (middle h e hr hs).2
    have g := (middle h ev hs (mt dual.mp hr)).2
    simp only [LinearMap.smul_apply, map_smul, f.base, f.slope, g.base, g.slope, h.square e]
    apply pair_zero <;> match_scalars <;> field_simp <;> ring

theorem kill (p : 0 < b) (le : b ≤ 1) (v : Twin E) :
    (right h b).atRoot b (P v) = 0 := by
  let T := (right h b).atRoot b
  have eq : T.comp (P.comp (axis E)) = 0 :=
    Modes.ext h.symmetric _ _ (fun _ _ u e ↦ kill_on h p le u e)
  have zero (x) : T (P (axis E x)) = 0 := LinearMap.congr_fun eq x
  have rot (x) : T (turn E x) = turn E (T x) := coupled_turn _ _ x
  change T (P v) = 0
  rw [resolve v, map_add, h.rotate, map_add, rot, zero, zero, map_zero, add_zero]

end Factors

end Submersion.Interval.Local.Rational
