module

public import GlobalResolutions.AffineGroup

@[expose] public section

/-!
# The affine crossed module

Arrows (g, m) have target g • m. The coefficient group over each point
is the additive real line. Transport changes the point and keeps the
scalar. The boundary of a label is placed on the right at the source.
-/

open scoped Matrix Matrix.Norms.Operator ContDiff
open NormedSpace

noncomputable section

namespace GlobalResolutions.Affine

def boundary (m : Plane) (h : ℝ) : PosAff :=
  ⟨Real.exp (-(h * m.2)), m.1 * h * phi (h * m.2), Real.exp_pos _⟩

theorem exp_boundary (m : Plane) (h : ℝ) :
    exp (h • Z m) = (boundary m h).matrix := exp_Z m h

/-- Differentiation at the unit recovers the resolution generator (−y, x). -/
theorem boundary_tangent (m : Plane) :
    HasDerivAt (fun h => ((boundary m h).a, (boundary m h).b)) (-m.2, m.1) (0 : ℝ) := by
  have ha : HasDerivAt (fun h => Real.exp (-(h * m.2))) (-m.2) (0 : ℝ) := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const m.2).neg.exp)
  have hp : DifferentiableAt ℝ (fun h => phi (h * m.2)) (0 : ℝ) :=
    (smooth_phi.differentiable (by simp) _).comp 0 ((hasDerivAt_id' (0 : ℝ)).mul_const m.2).differentiableAt
  have hb : HasDerivAt (fun h => m.1 * h * phi (h * m.2)) m.1 (0 : ℝ) := by
    simpa [Pi.mul_def] using ((hasDerivAt_id' (0 : ℝ)).const_mul m.1).mul hp.hasDerivAt
  exact ha.prodMk hb

theorem Z_annihilates (m : Plane) : Z m *ᵥ ![m.1, m.2] = 0 := by
  ext i
  fin_cases i <;> simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem Z_equivariant (g : PosAff) (m : Plane) :
    SemiconjBy g.matrix (Z m) (Z (g • m)) := by
  change g.matrix * Z m = Z (g • m) * g.matrix
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PosAff.matrix, Z, PosAff.act] <;> ring

@[simp] theorem boundary_zero (m : Plane) : boundary m 0 = 1 := by
  apply PosAff.matrix_injective
  rw [← exp_boundary, zero_smul, exp_zero, PosAff.matrix_one]

theorem boundary_add (m : Plane) (h k : ℝ) :
    boundary m (h + k) = boundary m h * boundary m k := by
  apply PosAff.matrix_injective
  rw [PosAff.matrix_mul, ← exp_boundary, ← exp_boundary, ← exp_boundary, add_smul]
  exact exp_add_of_commute (((Commute.refl (Z m)).smul_left h).smul_right k)

@[simp] theorem boundary_neg (m : Plane) (h : ℝ) :
    boundary m (-h) = (boundary m h)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← boundary_add, neg_add_cancel, boundary_zero]

@[simp] theorem boundary_fixes (m : Plane) (h : ℝ) : boundary m h • m = m := by
  rw [PosAff.act]
  apply Prod.ext
  · change Real.exp (-(h * m.2)) * m.1 + m.1 * h * phi (h * m.2) * m.2 = m.1
    rw [exp_neg_eq]
    ring
  · rfl

theorem boundary_slide (g : PosAff) (m : Plane) (h : ℝ) :
    g * boundary m h = boundary (g • m) h * g := by
  apply PosAff.matrix_injective
  rw [PosAff.matrix_mul, PosAff.matrix_mul, ← exp_boundary, ← exp_boundary]
  exact ((Z_equivariant g m).smul_right h).exp_right

theorem boundary_equivariant (g : PosAff) (m : Plane) (h : ℝ) :
    g * boundary m h * g⁻¹ = boundary (g • m) h := by
  rw [boundary_slide, mul_inv_cancel_right]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_boundary {m : E → Plane} {h : E → ℝ}
    (hm : ContDiff ℝ ∞ m) (hh : ContDiff ℝ ∞ h) :
    PosAff.Smooth (fun t => boundary (m t) (h t)) :=
  ⟨(hh.mul hm.snd).neg.exp, (hm.fst.mul hh).mul (smooth_phi.comp (hh.mul hm.snd))⟩

/-- Transport in the additive group bundle over the action groupoid. -/
def transport (g : PosAff) (v : Plane × ℝ) : Plane × ℝ := (g • v.1, v.2)

@[simp] theorem transport_one (v : Plane × ℝ) : transport 1 v = v := by
  simp [transport]

theorem transport_add (g : PosAff) (m : Plane) (h k : ℝ) :
    transport g (m, h + k) =
      (g • m, (transport g (m, h)).2 + (transport g (m, k)).2) := rfl

theorem transport_mul (g f : PosAff) (v : Plane × ℝ) :
    transport (g * f) v = transport g (transport f v) := by
  simp only [transport, mul_smul]

theorem smooth_transport {g : E → PosAff} {v : E → Plane × ℝ}
    (hg : PosAff.Smooth g) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun t => transport (g t) (v t)) :=
  (hg.act hv.fst).prodMk hv.snd

/-- The crossed-module laws for this action on the additive real bundle. -/
structure IsScalarCrossedModule (D : Plane → ℝ → PosAff) : Prop where
  smooth : PosAff.Smooth (fun p : Plane × ℝ => D p.1 p.2)
  zero : ∀ m, D m 0 = 1
  add : ∀ m h k, D m (h + k) = D m h * D m k
  fixes : ∀ m h, D m h • m = m
  equivariant : ∀ g m h, g * D m h * g⁻¹ = D (g • m) h
  peiffer : ∀ m h k, transport (D m h) (m, k) = (m, h + k - h)

theorem affine_crossed_module : IsScalarCrossedModule boundary where
  smooth := smooth_boundary contDiff_fst contDiff_snd
  zero := boundary_zero
  add := boundary_add
  fixes := boundary_fixes
  equivariant := boundary_equivariant
  peiffer m h k := by simp [transport, add_comm h k]

/-- Horizontal composition adds the two labels, even at the singular point. -/
theorem horizontal_target (f g : PosAff) (m : Plane) (h k : ℝ) :
    (f * boundary (g • m) k) * (g * boundary m h) =
      (f * g) * boundary m (k + h) := by
  rw [boundary_add, mul_assoc f, ← mul_assoc (boundary (g • m) k), ← boundary_slide,
    mul_assoc g, mul_assoc f]

theorem boundary_eq_one_iff (m : Plane) (h : ℝ) :
    boundary m h = 1 ↔ h = 0 ∨ m = 0 := by
  constructor
  · intro he
    have ha : Real.exp (-(h * m.2)) = 1 := congrArg PosAff.a he
    have hb : m.1 * h * phi (h * m.2) = 0 := congrArg PosAff.b he
    rw [Real.exp_eq_one_iff, neg_eq_zero, mul_eq_zero] at ha
    rcases ha with hh | hy
    · exact Or.inl hh
    rw [hy, mul_zero, phi_zero, mul_one, mul_eq_zero] at hb
    exact hb.elim (fun hx => Or.inr (Prod.ext hx hy)) Or.inl
  · rintro (rfl | rfl)
    · exact boundary_zero m
    · ext <;> simp [boundary]

/-- The group of 2-automorphisms of the identity arrow at a point. -/
def secondIsotropy (m : Plane) : AddSubgroup ℝ where
  carrier := {h | boundary m h = 1}
  zero_mem' := boundary_zero _
  add_mem' := by
    intro h k hh hk
    change boundary m h = 1 at hh
    change boundary m k = 1 at hk
    change boundary m (h + k) = 1
    rw [boundary_add, hh, hk, one_mul]
  neg_mem' := by
    intro h hh
    change boundary m h = 1 at hh
    change boundary m (-h) = 1
    rw [boundary_neg, hh, inv_one]

theorem secondIsotropy_origin : secondIsotropy 0 = ⊤ := by
  ext h
  exact iff_of_true ((boundary_eq_one_iff _ _).mpr (Or.inr rfl)) (AddSubgroup.mem_top _)

theorem secondIsotropy_off_origin {m : Plane} (hm : m ≠ 0) : secondIsotropy m = ⊥ := by
  ext h
  change boundary m h = 1 ↔ h = 0
  simp [boundary_eq_one_iff, hm]

/-- For a varying object the label must vanish everywhere off its zero locus.
This applies in particular to jointly smooth families. -/
theorem isotropy_family_iff {T : Type*} (m : T → Plane) (h : T → ℝ) :
    (∀ t, h t ∈ secondIsotropy (m t)) ↔ ∀ t, m t ≠ 0 → h t = 0 := by
  change (∀ t, boundary (m t) (h t) = 1) ↔ _
  simp only [boundary_eq_one_iff]
  exact forall_congr' fun _ => or_iff_not_imp_right

end GlobalResolutions.Affine
