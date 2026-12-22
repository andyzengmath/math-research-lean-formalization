module

public import Submersion.Interval.Preparation.Stability

/-!
# One degree-reducing step on a fixed box

The bound on the quotient precedes the required accuracy. Only the
smallness threshold on the lower coefficients changes when the root
has to be closer to the origin.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Preparation

variable {a r B c : ℝ} {k : ℕ}

def Step (a r : ℝ) (s k : ℕ) (K η : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ j < k, ∃ q, Bound (box (2*a)) (s+j+2) q K ∧
    (∀ i ≤ j, ∀ x ∈ box (2*a), ‖cut 0 (i+(k-j)) f x - cut 0 i q x‖ ≤ η) ∧
    ∀ h v : ℝ → ℝ, Split r j h → (∀ x ∈ box (2*a), q x = h x * v x) →
      ∃ P, Split r k P ∧ ∀ x ∈ box (2*a), f x = P x * v x

theorem step (ha : a ∈ Ioo (0:ℝ) (1/4)) (hr : r ∈ Ioc (0:ℝ) a)
    (pb : 0 ≤ B) (pc : 0 < c) (s : ℕ) (pk : 0 < k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
      ∀ f : ℝ → ℝ, Bound (box (2*a)) (s+k+2) f B →
        LowerSmall k τ f → c ≤ ‖cut 0 k f 0‖ → Step a r s k K η f := by
  obtain ⟨L, _, quadStep⟩ := exact_quadratic ha (s+k) B
  let K := max B L
  have bk : B ≤ K := le_max_left _ _
  have lk : L ≤ K := le_max_right _ _
  refine ⟨K, pb.trans bk, ?_⟩
  intro η pη
  obtain ⟨d, hd, acc⟩ := choose_radius pη hr.1 K
  have da := hd.2.trans_le hr.2
  have pa : 0 < 2*a := by linarith [ha.1]
  have le : d ≤ 2*a := by linarith [ha.1]
  have sm : d ≤ 1 := by linarith [ha.2]
  obtain ⟨τ, pt, find⟩ := detect B pk (by omega : k < s+k+2) pc hd.1 le sm
  refine ⟨τ, pt, ?_⟩
  intro f bf low big
  rcases find f bf low big with ⟨z, hz, zero⟩ | ⟨hk, z, hz, b, hb, zero⟩
  · have center := box_mono le hz
    have bq := (bf.divided_bound center).weaken bk
    have eq (x) (hx : x ∈ box (2*a)) : f x = (x-z)*divided z f x := by
      simpa only [zero, sub_zero, smul_eq_mul] using sub_eq_smul bf.on center hx
    refine ⟨k-1, by omega, divided z f, bq.lower (by omega), ?_, ?_⟩
    · intro i hi x hx
      rw [show k - (k-1) = 1 by omega]
      exact (linear_close bf.on bq eq pa hz (by omega : i+1 ≤ _) hx).trans acc
    · intro h v sp val
      refine ⟨fun x ↦ (x-z)*h x, ?_, fun x hx ↦ ?_⟩
      · have split := Split.linear z (box_mono hd.2.le hz) sp
        rwa [Nat.sub_add_cancel pk] at split
      · rw [eq x hx, val x hx, mul_assoc]
  · obtain ⟨q, bq, eq⟩ := quadStep z (box_mono da.le hz) b ⟨hb.1, hb.2.trans da⟩ f bf zero
    have bK := bq.weaken lk
    refine ⟨k-2, by omega, q, bK.lower (by omega), ?_, ?_⟩
    · intro i hi x hx
      rw [show k - (k-2) = 2 by omega]
      exact (quadratic_close bf.on bK eq pa hz hb sm (by omega : i+2 ≤ _) hx).trans acc
    · intro h v sp val
      refine ⟨fun x ↦ quad z b x * h x, ?_, fun x hx ↦ ?_⟩
      · have split := Split.quadratic z b (box_mono hd.2.le hz) ⟨hb.1, hb.2.trans hd.2⟩ sp
        rw [Nat.sub_add_cancel hk] at split
        exact split
      · rw [eq x hx, val x hx, mul_assoc]

end Submersion.Interval.Local.Preparation
