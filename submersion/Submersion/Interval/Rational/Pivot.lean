module

public import Submersion.Interval.Rational.Compression

/-!
# Algebra of a single linear or quadratic factor

Factor the scalar block qI as DE. When q vanishes, D and E specialize
to complementary projections and the range of D must come from Y.
This prevents the factorization from enlarging the image at that fiber.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {p d : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

def eye (p : ℕ) : Mat p p := fun i ↦ Pi.single i 1

theorem eye_norm (p : ℕ) : ‖eye p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ ?_
  simp only [eye, Pi.single_apply]
  split <;> simp

theorem eye_mix (Y : Fin p → V) : mix (eye p) Y = Y := by
  funext i
  simp [mix, eye, Pi.single_apply, ite_smul]

theorem mix_eye (Z : Mat d p) : mix Z (eye p) = Z := by
  funext i j
  simp [mix, eye, Pi.single_apply, Finset.sum_apply]

theorem mix_zero (Z : Mat d p) : mix Z (0 : Fin p → V) = 0 := by
  ext i
  simp [mix]

theorem zero_mix (Y : Fin p → V) : mix (0 : Mat d p) Y = 0 := by
  ext i
  simp [mix]

theorem sub_mix (Z T : Mat d p) (Y : Fin p → V) :
    mix (Z-T) Y = mix Z Y - mix T Y := by
  funext i
  simp only [mix, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem matrix_ext {Z T : Mat d p} (h : ∀ v : Fin p → ℝ, mix Z v = mix T v) : Z = T := by
  funext i j
  have e := h (col (eye p) j)
  have val (A : Mat d p) : mix A (col (eye p) j) = col A j := by
    funext k
    simp [mix, eye, col, Pi.single_apply]
  rw [val, val] at e
  exact congrFun e i

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {h q : ℝ} {Z U : Mat d p} {Y R : Rows H p} {W : Rows H d}
  {A D E G : Mat p p} {C : Mat d p} {L : Rows H p}

structure Pivot (q : ℝ) (Y : Rows H p) (D E : Mat p p) : Prop where
  de : mix D E = q • eye p
  ed : mix E D = q • eye p
  root : q = 0 → D + E = eye p ∧ ∀ v : Fin p → ℝ, ∃ w, mix D v = atVector Y w

theorem Pivot.de_apply (f : Pivot q Y D E) (X : Fin p → V) : mix D (mix E X) = q • X := by
  rw [← mix_assoc, f.de, smul_mix, eye_mix]

theorem Pivot.ed_apply (f : Pivot q Y D E) (X : Fin p → V) : mix E (mix D X) = q • X := by
  rw [← mix_assoc, f.ed, smul_mix, eye_mix]

theorem Pivot.cover (f : Pivot q Y D E) (right : mix D R = Y) (v : Fin p → ℝ) :
    ∃ e w, mix E e + atVector R w = v := by
  by_cases z : q = 0
  · obtain ⟨s, span⟩ := f.root z
    obtain ⟨u, hu⟩ := span v
    have ker : mix D (v - atVector R u) = 0 := by
      rw [mix_sub, ← at_mix, right, hu, sub_self]
    have eq := congrArg (fun T ↦ mix T (v - atVector R u)) s
    simp only [add_mix, ker, zero_add, eye_mix] at eq
    exact ⟨v - atVector R u, u, by rw [eq, sub_add_cancel]⟩
  · refine ⟨q⁻¹ • mix D v, 0, ?_⟩
    rw [mix_smul, f.ed_apply, inv_smul_smul₀ z]
    funext i
    simp [atVector]

structure Reduced (h : ℝ) (Z : Mat d p) (Y : Rows H p) (W : Rows H d)
    (D E : Mat p p) (U : Mat d p) (R : Rows H p) : Prop where
  left : mix U E = Z
  right : mix D R = Y
  compatible : Compatible h U R W

theorem reduce_off (nz : q ≠ 0) (f : Pivot q Y D E) (left : mix Z D = q • U)
    (right : mix E Y = q • R) (com : Compatible (q*h) Z Y W) :
    Reduced h Z Y W D E U R := by
  have l : mix U E = Z := by
    apply (smul_right_inj nz).mp
    rw [← smul_mix, ← left, mix_assoc, f.de, mix_smul, mix_eye]
  have r : mix D R = Y := by
    apply (smul_right_inj nz).mp
    rw [← mix_smul, ← right, f.de_apply]
  have c : h • W = mix U R := by
    apply (smul_right_inj nz).mp
    rw [smul_smul, equation com, ← l, mix_assoc, right, mix_smul]
  refine ⟨l, r, ?_⟩
  intro w i
  have e := congrArg (fun T ↦ atVector T w) c
  rw [at_smul, at_mix] at e
  exact congrFun e i

theorem restore (f : Pivot q Y D E) (r : Reduced h Z Y W D E U R)
    (b : BlockFrame h U R W A C G L) :
    BlockFrame (q*h) Z Y W (mix D A) C (mix G E) L := by
  constructor
  · intro e w
    rw [mix_assoc G, mix_assoc D, b.top, mix_add, mix_smul, f.de_apply,
      ← at_mix, r.right, smul_smul, mul_comm h q]
  · intro e w
    rw [mix_assoc G, b.bottom, ← mix_assoc, r.left]
  · intro j
    obtain ⟨v, w, e, c⟩ := b.image j
    obtain ⟨u, y, hy⟩ := f.cover r.right v
    have act {n : ℕ} (T : Rows H n) :
        h • atVector T y + atVector T w = atVector T (h • y + w) := by
      funext i
      simp [atVector]
    have out : mix U (atVector R y) = h • atVector W y := by
      rw [← at_mix, ← equation r.compatible, at_smul]
    refine ⟨u, h • y + w, ?_, ?_⟩
    · rw [col_mix, e, ← hy, mix_add, mix_smul, mix_add, f.de_apply, ← at_mix, r.right,
        ← at_mix, r.right, smul_add, smul_smul, mul_comm h q, add_assoc, act]
    · rw [c, ← hy, mix_add, ← mix_assoc, r.left, out, add_assoc, act]

end Submersion.Interval.Local.Rational
