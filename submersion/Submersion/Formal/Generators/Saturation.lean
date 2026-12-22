module

public import Submersion.Formal.Generators.Regular
public import Submersion.Formal.Ideal

/-!
# Saturation of the actual Taylor image

Two exact lifts have a flat discrepancy. Divide its entries by
one regular flat divisor and resolve the divisor in the two
coordinate germs. This changes the lifts by flat relations.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal.Generators

open MvPowerSeries

variable {q : ℕ} {a : Fin q → Base 2}

theorem cancel_relation {v : Fin q → Base 2} {r : Base 2}
    (c : ∀ t, r * t = 0 → t = 0) (h : r • v ∈ relations a) : v ∈ relations a := by
  change ∑ i, a i * v i = 0
  apply c
  rw [Finset.mul_sum]
  simp_rw [mul_left_comm r (a _)]
  exact h

theorem flat_pair {w : Fin q → Base 2} (h : w ∈ relations a)
    (flat : ∀ i, baseMap 2 (w i) = 0) :
    ∃ u ∈ relations a, ∃ v ∈ relations a,
      (∀ i, baseMap 2 (v i) = 0) ∧ w = z 0 • u + z 1 • v := by
  let b (i) : flatIdeal 2 := ⟨w i, flat i⟩
  obtain ⟨r, hr, _, y, e⟩ := common (P := ℝ) b
  let t (i) := (y i).val
  have eq : w = r.val • t := funext e
  have rel : t ∈ relations a := cancel_relation (r := r.val)
    (fun _ k ↦ hr.left (k.trans (mul_zero _).symm)) (eq ▸ h)
  have fr : baseMap 2 r.val = 0 := r.property
  obtain ⟨g, k, d⟩ := pair (r := r.val) (by rw [fr, map_zero])
  refine ⟨g • t, (relations a).smul_mem g rel, k • t, (relations a).smul_mem k rel, ?_, ?_⟩
  · intro i
    have f : baseMap 2 (t i) = 0 := (y i).property
    rw [Pi.smul_apply, smul_eq_mul, map_mul, f, mul_zero]
  rw [eq, d, add_smul, mul_smul, mul_smul]

abbrev indet (i : Fin 2) : Series 2 := X i

def Saturated (M : Submodule (Series 2) (Fin q → Series 2)) :=
  ∀ w, indet 0 • w ∈ M → indet 1 • w ∈ M → w ∈ M

theorem saturated (a : Fin q → Base 2) : Saturated (taylorImage a) := by
  intro w hx hy
  obtain ⟨k, hk, ek⟩ := hx
  obtain ⟨l, hl, el⟩ := hy
  have flat (i) : baseMap 2 ((z 1 • k - z 0 • l) i) = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, taylor_z, ek, el,
      indet]
    rw [mul_left_comm, sub_self]
  obtain ⟨u, hu, v, hv, fv, e⟩ := flat_pair ((relations a).sub_mem
    ((relations a).smul_mem (z 1) hk) ((relations a).smul_mem (z 0) hl)) flat
  have cross : z 1 • (k-v) = z 0 • (l+u) := by
    rw [smul_sub, smul_add]
    exact sub_eq_iff_eq_add.mpr (by rw [add_assoc, ← e, add_comm, sub_add_cancel])
  have rep (i) : baseMap 2 ((k-v) i) = indet 0 * w i := by
    rw [Pi.sub_apply, map_sub, fv, sub_zero, ek]
    rfl
  have div (i) : z 0 ∣ (k-v) i :=
    shift (t := (l+u) i) (congrFun cross i)
      (by rw [rep, map_mul, indet, constantCoeff_X, zero_mul])
  choose c hc using div
  have rel : z 0 • c ∈ relations a := by
    rw [← show k-v = z 0 • c from funext hc]
    exact (relations a).sub_mem hk hv
  refine ⟨c, cancel_relation (fun _ ↦ cancel) rel, fun i ↦ ?_⟩
  apply mul_left_cancel₀ (var_ne_zero 0)
  have ei := rep i
  rw [hc, map_mul, taylor_z] at ei
  exact ei

end Submersion.Formal.Generators
