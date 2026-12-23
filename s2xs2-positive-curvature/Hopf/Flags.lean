import Hopf.FlatPlane

/-!
# A common normal for the three background zero-area conditions

Each sphere projection of the two generators lies on one line. Independence
makes the two rows of line coefficients independent. The orbit-adjoint area
therefore detects the cross product of the two sphere normals.
-/

namespace Hopf.Ambient.Cheeger

private theorem multiple_of_cross_zero {x y : Vec} (hx : x ≠ 0) (h : cross x y = 0) :
    ∃ r : ℝ, y = r • x := by
  have hn : dot x x ≠ 0 := fun hz ↦ hx ((dot_zero_iff x).mp hz)
  have triple : dot x x • y - dot x y • x = cross (cross x y) x := by
    ext <;> simp [dot, cross] <;> ring
  rw [h] at triple
  have hs : dot x x • y = dot x y • x :=
    sub_eq_zero.mp (triple.trans (by ext <;> simp [cross]))
  refine ⟨(dot x x)⁻¹ * dot x y, ?_⟩
  rw [mul_smul, ← hs, smul_smul, inv_mul_cancel₀ hn, one_smul]

private theorem tangent_line {p x y : Vec} (hx : dot p x = 0) (hy : dot p y = 0)
    (h : cross x y = 0) :
    ∃ u : Vec, ∃ a b : ℝ, x = a • u ∧ y = b • u ∧ (a ≠ 0 ∨ b ≠ 0) ∧ dot p u = 0 := by
  by_cases hz : x = 0
  · exact ⟨y, 0, 1, hz.trans (zero_smul ℝ y).symm, (one_smul ℝ y).symm, Or.inr one_ne_zero, hy⟩
  · obtain ⟨r, hr⟩ := multiple_of_cross_zero hz h
    exact ⟨x, 1, r, (one_smul ℝ x).symm, hr, Or.inl one_ne_zero, hx⟩

private theorem combination (s t a b c d : ℝ) (u v : Vec) :
    add6 (scale6 s (a • u, c • v)) (scale6 t (b • u, d • v)) =
      ((s*a + t*b) • u, (s*c + t*d) • v) := by
  change (s • (a • u) + t • (b • u), s • (c • v) + t • (d • v)) = _
  simp only [add_smul, smul_smul]

private theorem adj_components (p : E) (u v : Vec) (a c : ℝ) :
    orbitAdj p (a • u, c • v) = a • cross p.1 u + c • cross p.2 v := by
  ext <;> simp [orbitAdj, add3, cross] <;> ring

private theorem adj_area (A B : Vec) (a b c d : ℝ) :
    cross (a • A + c • B) (b • A + d • B) = (b*c - a*d) • cross B A := by
  ext <;> simp [cross] <;> ring

private theorem dot_mul_right (s : ℝ) (x y : Vec) : dot x (s • y) = s * dot x y :=
  dot_scale_right s x y

private theorem dot_mul_left (s : ℝ) (x y : Vec) : dot (s • x) y = s * dot x y := by
  rw [dot_comm, dot_mul_right, dot_comm y x]

private theorem normal_ne {p u : Vec} (hp : dot p p = 1) (ht : dot p u = 0) (hu : u ≠ 0) :
    cross p u ≠ 0 := by
  intro hz
  have hp' : p ≠ 0 := fun h ↦ one_ne_zero (hp.symm.trans ((dot_zero_iff p).mpr h))
  obtain ⟨a, ha⟩ := multiple_of_cross_zero hp' hz
  have hzero : a = 0 := by simpa only [ha, dot_mul_right, hp, mul_one] using ht
  exact hu (by rw [ha, hzero, zero_smul])

private theorem normal_orthogonal_pair (p u : Vec) :
    dot (cross p u) p = 0 ∧ dot (cross p u) u = 0 := by
  constructor <;> simp only [dot, cross] <;> ring

private theorem unit_normal {n : Vec} (hn : n ≠ 0) :
    ∃ m : Vec, dot m m = 1 ∧ ∀ x : Vec, dot n x = 0 → dot m x = 0 := by
  have hpos : 0 < dot n n := lt_of_le_of_ne (dot_self_nonneg n)
    (fun h ↦ hn ((dot_zero_iff n).mp h.symm))
  have hs := Real.sqrt_pos.2 hpos
  refine ⟨(Real.sqrt (dot n n))⁻¹ • n, ?_, ?_⟩
  · rw [dot_mul_left, dot_mul_right]
    field_simp [hs.ne']
    nlinarith [Real.sq_sqrt hpos.le]
  · intro x hx
    rw [dot_mul_left, hx, mul_zero]

/-- At a unit pair, independent tangent generators with all three cross products zero
share one unit normal with both sphere points. -/
theorem common_normal (p P Q : E) (hp : unitSphereProduct p)
    (hP : tangentAt p P) (hQ : tangentAt p Q) (hi : Independent P Q)
    (hx : cross P.1 Q.1 = 0) (hy : cross P.2 Q.2 = 0)
    (hω : cross (orbitAdj p P) (orbitAdj p Q) = 0) :
    ∃ m : Vec, dot m m = 1 ∧ aligned m p ∧ aligned m P ∧ aligned m Q := by
  obtain ⟨u, a, b, hPu, hQu, hab, htu⟩ := tangent_line hP.1 hQ.1 hx
  obtain ⟨v, c, d, hPv, hQv, hcd, htv⟩ := tangent_line hP.2 hQ.2 hy
  have eP : P = (a • u, c • v) := Prod.ext hPu hPv
  have eQ : Q = (b • u, d • v) := Prod.ext hQu hQv
  have indep (s t : ℝ) (hu : (s*a + t*b) • u = 0) (hv : (s*c + t*d) • v = 0) :
      s = 0 ∧ t = 0 := by
    apply hi s t
    rw [eP, eQ, combination, hu, hv]
    rfl
  -- Cancel the second row, then the first, to isolate nonzero pure components.
  have hArea : (a*d - b*c) • u ≠ 0 := by
    intro hz
    obtain ⟨hd, hc⟩ := indep d (-c) (by rwa [show d*a + -c*b = a*d - b*c by ring])
      (by rw [show d*c + -c*d = 0 by ring, zero_smul])
    exact hcd.elim (fun hc' ↦ hc' (neg_eq_zero.mp hc)) (fun hd' ↦ hd' hd)
  have hDet : b*c - a*d ≠ 0 := by
    intro hz
    exact hArea (by rw [sub_eq_zero.mpr (sub_eq_zero.mp hz).symm, zero_smul])
  have hu : u ≠ 0 := fun hz ↦ hArea (by rw [hz, smul_zero])
  have hv : v ≠ 0 := by
    intro hz
    obtain ⟨hb, ha⟩ := indep (-b) a (by rw [show -b*a + a*b = 0 by ring, zero_smul])
      (by rw [hz, smul_zero])
    exact hab.elim (fun ha' ↦ ha' ha) (fun hb' ↦ hb' (neg_eq_zero.mp hb))
  rw [eP, eQ, adj_components, adj_components, adj_area] at hω
  have hBA := (smul_eq_zero.mp hω).resolve_left hDet
  obtain ⟨k, hk⟩ := multiple_of_cross_zero (normal_ne hp.2 htv hv) hBA
  obtain ⟨m, hm, orth⟩ := unit_normal (normal_ne hp.1 htu hu)
  obtain ⟨hp₁, hu₁⟩ := normal_orthogonal_pair p.1 u
  obtain ⟨hp₂, hv₂⟩ := normal_orthogonal_pair p.2 v
  have hm₁ := orth _ hu₁
  have hm₂ := orth v (by rw [hk, dot_mul_left, hv₂, mul_zero])
  refine ⟨m, hm, ⟨orth _ hp₁, orth _ (by rw [hk, dot_mul_left, hp₂, mul_zero])⟩, ?_, ?_⟩
  · exact ⟨by rw [hPu, dot_mul_right, hm₁, mul_zero], by rw [hPv, dot_mul_right, hm₂, mul_zero]⟩
  · exact ⟨by rw [hQu, dot_mul_right, hm₁, mul_zero], by rw [hQv, dot_mul_right, hm₂, mul_zero]⟩

end Hopf.Ambient.Cheeger
