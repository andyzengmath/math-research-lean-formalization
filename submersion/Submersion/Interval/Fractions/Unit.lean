module

public import Submersion.Interval.Fractions.Chain
public import Submersion.Interval.Fractions.Reduction
public import Submersion.Interval.Local.Calculus

/-!
# Uniform control of nearby products and the far reciprocal

The far polynomial may have large coefficients. Divide it by its absolute
value at zero before using the polynomial estimates and differentiating
the reciprocal.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Polynomial

variable {a : ℝ} {D : ℕ} {P G : ℝ[X]} {f : ℝ → ℝ}

theorem Near.polynomial (n : Near a f) :
    ∃ P : ℝ[X], P.natDegree ≤ 2 ∧ f = fun t ↦ P.eval t := by
  cases n with
  | linear z _ =>
    exact ⟨X-C z, by rw [natDegree_X_sub_C]; decide, by simp⟩
  | quadratic z β _ _ _ =>
    refine ⟨(X-C z)^2+C (β^2), ?_, ?_⟩
    · rw [natDegree_add_C, natDegree_pow, natDegree_X_sub_C]
    simp [quad, funext_iff]

theorem Near.zeros (n : Near a f) : {t | f t = 0}.Finite := by
  cases n with
  | linear z _ =>
    exact (finite_singleton z).subset fun _ h ↦ sub_eq_zero.mp h
  | quadratic z β _ p _ =>
    apply (finite_singleton z).subset
    intro x hx
    exact ((show 0 < quad z β x by unfold quad; positivity).ne' hx).elim

theorem near_jets (ha : 0 < a) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, Near a u → Bound (window a) m u K := by
  obtain ⟨K, pk, b⟩ := polynomial_jets ha m 2 (zero_le_one.trans (room_one ha))
  refine ⟨K, pk, fun u h ↦ ?_⟩
  obtain ⟨P, d, rfl⟩ := h.polynomial
  exact b P d fun _ hx ↦ h.value ha hx

theorem chain_jets (ha : 0 < a) (m n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u, Chain a n u → Bound (window a) m u K := by
  have one : Bound (window a) m (fun _ ↦ (1:ℝ)) 1 := constant_bound m (by simp)
  induction n with
  | zero =>
    refine ⟨1, zero_le_one, fun u p ↦ ?_⟩
    cases p
    exact one
  | succ n ih =>
    obtain ⟨K, pk, b⟩ := ih
    obtain ⟨A, pa, c⟩ := near_jets ha m
    refine ⟨max 1 (2^m * A * K), zero_le_one.trans (le_max_left _ _), fun u p ↦ ?_⟩
    cases p with
    | one => exact one.weaken (le_max_left _ _)
    | step nf tail => exact ((c _ nf).smul (b _ tail)).weaken (le_max_right _ _)

theorem Comparable.floor (r : Comparable a D P G) (ha : 0 < a)
    (hit : ∃ x ∈ window a, |P.eval x| = 1) {y : ℝ} (hy : y ∈ window a) :
    (room a ^ D)⁻¹ ≤ |G.eval y| := by
  obtain ⟨x, hx, he⟩ := hit
  have hp : 0 < room a := zero_lt_one.trans_le (room_one ha)
  rw [inv_le_iff_one_le_mul₀' (by positivity), ← he]
  exact (r x hx y hy).1

theorem regular_inverse (d : G.natDegree ≤ D) (h : ∀ t ∈ window a, G.eval t ≠ 0) :
    Regular a D (fun t ↦ (G.eval t)⁻¹) := by
  refine ⟨1, G, by simp, d, fun x hx ↦ ⟨h x hx, ?_⟩⟩
  simp

theorem unit_jets (ha : 0 < a) (D m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ P G : ℝ[X], G.natDegree ≤ D → Comparable a D P G →
      (∃ x ∈ window a, |P.eval x| = 1) →
      (∀ x ∈ window a, G.eval x ≠ 0) ∧ Bound (window a) m (fun t ↦ (G.eval t)⁻¹) K := by
  let L := room a ^ D
  have pos : 0 < room a := zero_lt_one.trans_le (room_one ha)
  have pl : 0 < L := pow_pos pos D
  obtain ⟨A, _, b⟩ := polynomial_jets ha m D pl.le
  have il := invCost_nonneg A (inv_pos.mpr pl) m
  refine ⟨L * invCost A L⁻¹ m, mul_nonneg pl.le il, ?_⟩
  intro P G d r hit
  have lb (x) (hx : x ∈ window a) : L⁻¹ ≤ |G.eval x| := r.floor ha hit hx
  have nz (x) (hx : x ∈ window a) := (inv_pos.mpr pl).trans_le (lb x hx)
  have h0 : (0:ℝ) ∈ window a := ⟨by linarith, ha.le⟩
  let c := |G.eval 0|
  have pc : 0 < c := nz _ h0
  let F := C c⁻¹ * G
  have h (x) : |F.eval x| = c⁻¹ * |G.eval x| := by
    rw [show F = C c⁻¹ * G from rfl, eval_C_mul, abs_mul, abs_of_pos (inv_pos.mpr pc)]
  have upper (x) (hx : x ∈ window a) : |F.eval x| ≤ L := by
    rw [h, inv_mul_le_iff₀ pc, mul_comm]
    exact (r x hx _ h0).2
  have lower (x) (hx : x ∈ window a) : L⁻¹ ≤ ‖F.eval x‖ := by
    rw [Real.norm_eq_abs, h, le_inv_mul_iff₀ pc, mul_inv_le_iff₀ pl, mul_comm]
    exact (r _ h0 x hx).2
  have inv := (b F ((natDegree_C_mul_le ..).trans d) upper).inv (inv_pos.mpr pl) lower
  have eq : (fun t ↦ c⁻¹ • (F.eval t)⁻¹) = fun t ↦ (G.eval t)⁻¹ := by
    funext t
    simp only [F, eval_C_mul, smul_eq_mul, mul_inv, inv_inv]
    rw [← mul_assoc, inv_mul_cancel₀ pc.ne', one_mul]
  have jets := bound_scale inv (inv_pos.mpr pc).le
  rw [eq] at jets
  exact ⟨fun x hx ↦ abs_pos.mp (nz x hx), jets.weaken
    (mul_le_mul_of_nonneg_right ((inv_le_comm₀ pc pl).mpr (lb _ h0)) il)⟩

end Submersion.Interval.Fractions
