import Hopf.RealMetric
import Hopf.Analysis

/-!
# The lowered Koszul identity for the rotation field

The ambient directional derivatives use the Fréchet derivative. On the sphere product
the four choices of angular and normal fields in (6.1) are tangent, so all three
derivatives of scalar pairings on the Koszul right-hand side are along tangent fields.
-/

noncomputable section

open scoped ContDiff

namespace Hopf.Ambient

/-- Differentiate a scalar or vector field along the ambient field `X`. -/
def dirAlong {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : E → E) (Y : E → F) (p : E) : F :=
  fderiv ℝ Y p (X p)

/-- The ambient Lie bracket with convention `[X,Y] = D_X Y - D_Y X`. -/
def fieldBracket (X Y : E → E) (p : E) : E := dirAlong X Y p - dirAlong Y X p

private def koszulCovector (t : ℝ) (p u : E) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := initial t p u
    map_add' := fun v w ↦ by simpa only [g_initial] using g_add t 0 p u v w
    map_smul' := fun c v ↦ by
      simpa only [g_initial, RingHom.id_apply, smul_eq_mul] using g_smul t 0 p u v c }

private def koszulRotation : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap {
    toFun := L
    map_add' := by
      intro u v
      ext <;> simp [L, orbit, cross, eB, add_comm]
    map_smul' := by
      intro c u
      ext <;> simp [L, orbit, cross, eB, smul_eq_mul] }

/-- In constant ambient coordinates the infinitesimal rotation has constant derivative. -/
theorem dirAlong_rotation (X : E → E) (p : E) : dirAlong X L p = L (X p) := by
  change fderiv ℝ koszulRotation p (X p) = koszulRotation (X p)
  rw [koszulRotation.fderiv]

/-- Chain rule along the graph: split its velocity into the two product summands. -/
private theorem koszul_graph_deriv (F : E × E → ℝ) (Y : E → E) (p w : E)
    (hF : DifferentiableAt ℝ F (p, Y p)) (hY : DifferentiableAt ℝ Y p) :
    fderiv ℝ (fun q ↦ F (q, Y q)) p w =
      fderiv ℝ (fun q ↦ F (q, Y p)) p w +
      fderiv ℝ (fun v ↦ F (p, v)) (Y p) (fderiv ℝ Y p w) := by
  change fderiv ℝ (F ∘ fun q ↦ (id q, Y q)) p w =
    fderiv ℝ (F ∘ fun q ↦ (q, Y p)) p w +
    fderiv ℝ (F ∘ fun v ↦ (p, v)) (Y p) (fderiv ℝ Y p w)
  rw [(hF.hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk hY.hasFDerivAt)).fderiv,
    (hF.hasFDerivAt.comp p (hasFDerivAt_prodMk_left p (Y p))).fderiv,
    (hF.hasFDerivAt.comp (Y p) (hasFDerivAt_prodMk_right p (Y p))).fderiv]
  change fderiv ℝ F (p, Y p) (w, fderiv ℝ Y p w) =
    fderiv ℝ F (p, Y p) (w, 0) + fderiv ℝ F (p, Y p) (0, fderiv ℝ Y p w)
  rw [← map_add]
  simp

/-- Leibniz rule for the actual scalar pairing of two moving vector fields. -/
theorem dirAlong_initial (t : ℝ) (X Y Z : E → E) (p : E) (hp : unitSphereProduct p)
    (hY : ContDiffAt ℝ ∞ Y p) (hZ : ContDiffAt ℝ ∞ Z p) :
    dirAlong X (fun q ↦ initial t q (Y q) (Z q)) p =
      dInitial t p (X p) (Y p) (Z p) +
      initial t p (dirAlong X Y p) (Z p) + initial t p (Y p) (dirAlong X Z p) := by
  have hd := (denominator_pos p hp).ne'
  let F := fun z : E × E ↦ initial t z.1 (Y z.1) z.2
  let G := fun z : E × E ↦ initial t z.1 z.2 (Z p)
  have hF : ContDiffAt ℝ ∞ F (p, Z p) :=
    smooth_initial contDiffAt_const contDiffAt_fst hY.fst' contDiffAt_snd hd
  have hG : ContDiffAt ℝ ∞ G (p, Y p) :=
    smooth_initial contDiffAt_const contDiffAt_fst contDiffAt_snd contDiffAt_const hd
  change fderiv ℝ (fun q ↦ F (q, Z q)) p (X p) = _
  rw [koszul_graph_deriv F Z p (X p) (hF.differentiableAt (by simp))
    (hZ.differentiableAt (by simp))]
  change fderiv ℝ (fun q ↦ G (q, Y q)) p (X p) + _ = _
  rw [koszul_graph_deriv G Y p (X p) (hG.differentiableAt (by simp))
    (hY.differentiableAt (by simp))]
  have hleft : (fun v ↦ G (p, v)) = koszulCovector t p (Z p) := by
    funext v
    exact initial_symm t p v (Z p)
  rw [hleft, (koszulCovector t p (Z p)).fderiv]
  change dInitial t p (X p) (Y p) (Z p) +
    initial t p (Z p) (dirAlong X Y p) +
    fderiv ℝ (koszulCovector t p (Y p)) (Z p) (dirAlong X Z p) = _
  rw [(koszulCovector t p (Y p)).fderiv, initial_symm t p (Z p) (dirAlong X Y p)]
  rfl

/-- The six-term Koszul expression in (6.1) with `gτ = initial t`. -/
def koszulRHS (t : ℝ) (X Z : E → E) (p : E) : ℝ :=
  dirAlong X (fun q ↦ initial t q (L q) (Z q)) p +
  dirAlong L (fun q ↦ initial t q (X q) (Z q)) p -
  dirAlong Z (fun q ↦ initial t q (X q) (L q)) p -
  initial t p (X p) (fieldBracket L Z p) + initial t p (L p) (fieldBracket Z X p) +
  initial t p (Z p) (fieldBracket X L p)

/-- The ambient coordinate formula for the lowered derivative equals the Koszul expression. -/
theorem lowerL_eq_koszul (t : ℝ) (X Z : E → E) (p : E) (hp : unitSphereProduct p)
    (hX : ContDiffAt ℝ ∞ X p) (hZ : ContDiffAt ℝ ∞ Z p) :
    2 * lowerL t p (X p) (Z p) = koszulRHS t X Z p := by
  have hL : ContDiffAt ℝ ∞ L p := koszulRotation.contDiff.contDiffAt
  have hsub (u v w : E) : initial t p u (v - w) = initial t p u v - initial t p u w :=
    (koszulCovector t p u).map_sub v w
  unfold koszulRHS lowerL
  rw [dirAlong_initial t X L Z p hp hL hZ, dirAlong_initial t L X Z p hp hX hZ,
    dirAlong_initial t Z X L p hp hX hL]
  simp only [fieldBracket, hsub, dirAlong_rotation]
  rw [initial_symm t p (dirAlong L X p) (Z p), initial_symm t p (dirAlong Z X p) (L p),
    initial_symm t p (L (X p)) (Z p)]
  ring

/-- The five polynomial fields of (6.1) are smooth on the entire ambient space. -/
theorem koszul_fields_smooth (p : E) :
    ContDiffAt ℝ ∞ Eu p ∧ ContDiffAt ℝ ∞ Ev p ∧ ContDiffAt ℝ ∞ Ns p ∧
    ContDiffAt ℝ ∞ Nt p ∧ ContDiffAt ℝ ∞ L p := by
  refine ⟨?_, ?_, ?_, ?_, koszulRotation.contDiff.contDiffAt⟩
  · unfold Eu
    fun_prop
  · unfold Ev
    fun_prop
  · unfold Ns zs
    fun_prop
  · unfold Nt zt
    fun_prop

/-- At every unit pair the two angular fields, two normal fields and rotation are tangent. -/
theorem koszul_fields_tangent (p : E) (hp : unitSphereProduct p) :
    tangentAt p (Eu p) ∧ tangentAt p (Ev p) ∧ tangentAt p (Ns p) ∧
    tangentAt p (Nt p) ∧ tangentAt p (L p) := by
  have horb := orbit_tangent p (eC : V3 ℝ)
  have hz (x : V3 ℝ) : dot x zero3 = 0 := by simp [dot, zero3]
  have hn (x : V3 ℝ) (hx : dot x x = 1) : dot x (sub3 eC (scale3 (dot eC x) x)) = 0 := by
    calc
      _ = dot x eC - dot eC x * dot x x := by simp only [dot, sub3, scale3]; ring
      _ = 0 := by rw [hx, dot_comm x eC]; ring
  exact ⟨⟨horb.1, hz _⟩, ⟨hz _, horb.2⟩, ⟨hn _ hp.1, hz _⟩, ⟨hz _, hn _ hp.2⟩,
    orbit_tangent p eB⟩

/-- Simultaneous specialization to the four entries of the columns `P_u` and `P_v`. -/
theorem lowerL_koszul_entries (t : ℝ) (p : E) (hp : unitSphereProduct p) (X Z : E → E)
    (hX : X = Eu ∨ X = Ev) (hZ : Z = Ns ∨ Z = Nt) :
    2 * lowerL t p (X p) (Z p) = koszulRHS t X Z p := by
  obtain ⟨hu, hv, hs, ht, _⟩ := koszul_fields_smooth p
  apply lowerL_eq_koszul t X Z p hp
  · rcases hX with rfl | rfl <;> assumption
  · rcases hZ with rfl | rfl <;> assumption

end Hopf.Ambient
