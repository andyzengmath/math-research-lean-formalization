module

public import CohesiveK.Grading

import Mathlib.Tactic.Abel

/-!
# Contracting coefficient-acyclic twists

This is the acyclicity argument of §4 for the cubic algebra. Lift a coefficient
contraction through the grading, then correct it by the length-three geometric series.
The corrected homotopy is right-linear and has total degree −1.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Cubic.Twist

open LinearMap Function Module

universe u

variable {k : Type u} [Field k] {A : Twist k}

/-- Contractibility in the full Hom complex. -/
def Contractible (A : Twist k) : Prop :=
  ∃ H : Module.End k (Forms A.V), FormDegree A A (-1) H ∧ RightLinear H ∧
    ∀ v, A.total (H v) + H (A.total v) = v

theorem Acyclic.contraction (ha : A.Acyclic) :
    ∃ h : Module.End k A.V, ∀ v, A.δ (h v) + h (A.δ v) = v := by
  let p : A.V →ₗ[k] A.δ.ker := A.δ.codRestrict _ fun v ↦ A.δ_sq v
  have surj : Surjective p := by
    intro z
    obtain ⟨v, hv⟩ := ha z.val z.property
    exact ⟨v, Subtype.ext hv⟩
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr surj)
  have lift (z : A.δ.ker) : A.δ (s z) = z.val := congrArg Subtype.val (DFunLike.congr_fun hs z)
  let r := (LinearMap.id - s.comp p).codRestrict A.δ.ker fun v ↦ by
    change A.δ (v - s (p v)) = 0
    rw [map_sub, lift]
    exact sub_self _
  have rd (v : A.V) : r (A.δ v) = p v := by
    apply Subtype.ext
    change A.δ v - s (p (A.δ v)) = A.δ v
    have hz : p (A.δ v) = 0 := Subtype.ext (A.δ_sq v)
    rw [hz, map_zero, sub_zero]
  refine ⟨s.comp r, fun v ↦ ?_⟩
  change A.δ (s (r v)) + s (r (A.δ v)) = v
  rw [lift, rd]
  exact sub_add_cancel _ _

/-- Keep just the component in degree −1 of an arbitrary contraction. -/
theorem Acyclic.graded_contraction (ha : A.Acyclic) :
    ∃ h : Module.End k A.V, Degree A A (-1) h ∧ ∀ v, A.δ (h v) + h (A.δ v) = v := by
  obtain ⟨s, hs⟩ := ha.contraction
  let h := component A A (-1) s
  have eq : A.δ.comp h + h.comp A.δ = LinearMap.id := by
    apply A.on_pieces
    intro i v hv
    change A.δ (component A A (-1) s v) + component A A (-1) s (A.δ v) = v
    rw [component_on _ _ _ _ hv, component_on _ _ _ _ (A.δ_mem _ _ hv), δ_proj,
      show i + -1 + 1 = i by omega, show i + 1 + -1 = i by omega, ← map_add, hs]
    exact (A.projection i).map_id v hv
  exact ⟨h, component_degree _ _ _ _, fun v ↦ DFunLike.congr_fun eq v⟩

theorem InDegree.add {n : ℤ} {v w : Forms A.V} (hv : A.InDegree n v) (hw : A.InDegree n w) :
    A.InDegree n (v + w) :=
  ⟨add_mem hv.1 hw.1, add_mem hv.2.1 hw.2.1, add_mem hv.2.2 hw.2.2⟩

theorem InDegree.sub {n : ℤ} {v w : Forms A.V} (hv : A.InDegree n v) (hw : A.InDegree n w) :
    A.InDegree n (v - w) :=
  ⟨sub_mem hv.1 hw.1, sub_mem hv.2.1 hw.2.1, sub_mem hv.2.2 hw.2.2⟩

variable {V : Type*} [AddCommGroup V] [Module k V]

theorem act_add (v w : Forms V) (a : Forms k) : act (v + w) a = act v a + act w a := by
  ext <;> simp [act] <;> abel

theorem act_sub (v w : Forms V) (a : Forms k) : act (v - w) a = act v a - act w a := by
  ext <;> simp [act, smul_sub] <;> abel

theorem act_neg (v : Forms V) (a : Forms k) : act (-v) a = -act v a := by
  ext <;> simp [act] <;> abel

theorem act_zero (v : Forms V) : act v (0 : Forms k) = 0 := by
  ext <;> simp [act]

theorem divisible_by_x (v : Forms V) (hv : v.1 = 0) :
    ∃ w, v = act w (x k) := by
  refine ⟨(v.2.1, v.2.2, 0), ?_⟩
  ext <;> simp [act, x, hv]

/-- A right-linear operator with zero constant component raises the augmentation
filtration. Three applications vanish because x³ = 0. -/
theorem cube_zero (N : Module.End k (Forms V)) (lin : RightLinear N)
    (raises : ∀ v, (N v).1 = 0) (v : Forms V) : N (N (N v)) = 0 := by
  obtain ⟨w, hw⟩ := divisible_by_x (k := k) _ (raises v)
  obtain ⟨u, hu⟩ := divisible_by_x (k := k) _ (raises w)
  obtain ⟨z, hz⟩ := divisible_by_x (k := k) _ (raises u)
  rw [hw, lin, hu, lin, lin, hz, act_assoc, act_assoc, ← Cubic.mul_assoc, x_cube, act_zero]

/-- The defect of the naively extended homotopy. -/
def defect (A : Twist k) (h : Module.End k A.V) : Module.End k (Forms A.V) :=
  LinearMap.id - (A.total.comp (liftMap h) + (liftMap h).comp A.total)

theorem defect_apply (h : Module.End k A.V) (v : Forms A.V) :
    A.defect h v = v - (A.total (liftMap h v) + liftMap h (A.total v)) := rfl

theorem defect_right {h : Module.End k A.V} (deg : Degree A A (-1) h) :
    RightLinear (A.defect h) := by
  intro v a
  have sign : A.formSign (liftMap h v) = -liftMap h (A.formSign v) := by
    simpa using deg.lift_sign v
  rw [defect_apply, defect_apply, lift_right, signed_rule, signed_rule, sign, act_neg,
    map_add, lift_right, lift_right, act_sub, act_add]
  abel

theorem defect_degree {h : Module.End k A.V} (deg : Degree A A (-1) h)
    {i : ℤ} {v : Forms A.V} (hv : A.InDegree i v) : A.InDegree i (A.defect h v) := by
  have h₁ := A.total_degree _ _ (deg.lift _ _ hv)
  have h₂ := deg.lift _ _ (A.total_degree _ _ hv)
  rw [show i + -1 + 1 = i by omega] at h₁
  rw [show i + 1 + -1 = i by omega] at h₂
  exact hv.sub (h₁.add h₂)

theorem defect_commutes (h : Module.End k A.V) (v : Forms A.V) :
    A.total (A.defect h v) = A.defect h (A.total v) := by
  simp [defect_apply, A.total_sq]

/-- The polynomial inverse of 1 − N for a cube-zero defect N. -/
def series (N : Module.End k (Forms V)) : Module.End k (Forms V) :=
  LinearMap.id + N + N.comp N

theorem series_apply (N : Module.End k (Forms V)) (v : Forms V) :
    series N v = v + N v + N (N v) := rfl

theorem series_right {N : Module.End k (Forms V)} (h : RightLinear N) :
    RightLinear (series N) := by
  intro v a
  rw [series_apply, series_apply, h, h, act_add, act_add]

/-- Replace the coefficient contraction h by h (1 + N + N²). -/
theorem Acyclic.contractible (ha : A.Acyclic) : A.Contractible := by
  obtain ⟨h, deg, eq⟩ := ha.graded_contraction
  let N := A.defect h
  have lin : RightLinear N := defect_right deg
  have raises (v : Forms A.V) : (N v).1 = 0 := by
    change v.1 - (A.δ (h v.1) + h (A.δ v.1)) = 0
    rw [eq, sub_self]
  have comm (v : Forms A.V) : A.total (series N v) = series N (A.total v) := by
    simp only [series_apply, map_add, N, defect_commutes]
  refine ⟨(liftMap h).comp (series N), ?_, ?_, ?_⟩
  · intro i v hv
    have h₁ := defect_degree deg hv
    exact deg.lift i _ ((hv.add h₁).add (defect_degree deg h₁))
  · intro v a
    rw [LinearMap.comp_apply, LinearMap.comp_apply, series_right lin v a,
      lift_right h (series N v) a]
  · intro v
    have inverse (w : Forms A.V) :
        A.total (liftMap h w) + liftMap h (A.total w) = w - N w := by
      rw [show N w = _ from defect_apply h w, sub_sub_cancel]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← comm, inverse, series_apply,
      map_add, map_add, cube_zero N lin raises]
    abel

/-- Right-linear maps preserve the augmentation ideal. -/
theorem constant_zero {W : Type*} [AddCommGroup W] [Module k W]
    {F : Forms V →ₗ[k] Forms W} (h : RightLinear F) {v : Forms V} (hv : v.1 = 0) :
    (F v).1 = 0 := by
  obtain ⟨w, rfl⟩ := divisible_by_x (k := k) v hv
  rw [h]
  simp [act, x]

theorem Contractible.acyclic (hc : A.Contractible) : A.Acyclic := by
  obtain ⟨H, _, lin, he⟩ := hc
  intro v hv
  let u : Forms A.V := (v, 0, 0)
  have hz : (H (A.total u)).1 = 0 := constant_zero lin hv
  have h := congrArg Prod.fst (he u)
  change A.δ (H u).1 + (H (A.total u)).1 = v at h
  exact ⟨(H u).1, by rwa [hz, add_zero] at h⟩

/-- The null objects of the relation presentation are precisely the contractible twists. -/
theorem contractible_iff (A : Twist k) : A.Contractible ↔ A.Acyclic :=
  ⟨Contractible.acyclic, Acyclic.contractible⟩

end CohesiveK.Cubic.Twist
