module

public import Submersion.Interval.Fractions.RealCut

/-!
# From a small constant product to two controlled quotients

An exact linear multiple with a controlled quotient gives an arbitrarily
high power of the pole distance in its constant remainder. The spectral
projection uses half that exponent for each factor.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Local.Rational

variable {a z c A B K : ℝ} {m n b q r : ℕ}
  {Z G : ℝ → Mat b r} {Y H : ℝ → Mat r q} {W : ℝ → Mat b q}
  {U : Mat b r} {V : Mat r q} {P : Mat r r}

def constantCost (n r : ℕ) (A B : ℝ) :=
  B + (productCost n r A B + productCost n r (B+A) A)

theorem constant_product (ha : 0 < a) (h : Closest a z c)
    (bz : Bound (window a) n Z B) (by' : Bound (window a) n Y B)
    (bw : Bound (window a) n W B) (bg : Bound (window a) n G A)
    (bh : Bound (window a) n H A)
    (u : ∀ t ∈ window a, Z t = (t-z) • G t + U)
    (v : ∀ t ∈ window a, Y t = (t-z) • H t + V)
    (e : ∀ t ∈ window a, (t-z) • W t = mix (Z t) (Y t)) :
    ‖mix U V‖ ≤ constantCost n r A B * |z-c|^n := by
  have k : ‖(c-z) • G c‖ ≤ A := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.gap).trans (value bg h.mem)
  have le : ‖U‖ ≤ B+A := by
    have q : U = Z c - (c-z) • G c := by rw [u c h.mem, add_sub_cancel_left]
    rw [q]
    exact (norm_sub_le _ _).trans (add_le_add (value bz h.mem) k)
  apply small_line ha h (bw.sub ((bg.mix_bound by').add ((constant_bound n le).mix_bound bh)))
  intro t ht
  rw [smul_sub, e t ht, u t ht, add_mix, smul_mix, smul_add, v t ht, mix_add U, mix_smul U]
  abel

theorem bound_remainder {d p : ℕ} {F T : ℝ → Mat d p} {u : Mat d p}
    (ha : 0 < a) (h : Closest a z c) (out : z ∉ window a)
    (smooth : ∀ x ∈ window a, ContDiffAt ℝ ∞ F x) (bt : Bound (window a) m T A)
    (s : ‖u‖ ≤ K * |z-c|^(m+1))
    (e : ∀ x ∈ window a, F x = (x-z) • T x + u) :
    Bound (window a) m (quotient (fun t ↦ t-z) F) (A + 2^m * invLineCost m * K) := by
  have p := h.positive out
  have nz (x) (hx : x ∈ window a) := abs_pos.mp (p.trans_le (h.lower x hx))
  have err := absorb_line p h.gap h.lower (constant_bound m s)
  apply transfer_bound ha (bt.add err)
  · intro x hx
    exact ((contDiffAt_id.sub contDiffAt_const).inv (nz x hx)).smul (smooth x hx)
  intro x hx
  dsimp only [quotient]
  rw [e x hx, smul_add, inv_smul_smul₀ (nz x hx)]

theorem Closest.center (h : Closest a z c) : |z| ≤ a+1 := by
  linarith [h.gap, abs_le.mpr h.mem, abs_sub_abs_le_abs_sub z c]

def lineLeftCost (m r : ℕ) (A B : ℝ) :=
  (productCost m r A (dim r) + productCost m r B (1+dim r)) + 2^m * invLineCost m * dim r

def lineRightCost (m r b : ℕ) (A B K : ℝ) :=
  (productCost m r (1+dim r) A + productCost m r (dim r) B) +
    2^m * invLineCost m * (dim r * (√(b:ℝ)*K))

theorem left_quotient (ha : 0 < a) (h : Closest a z c) (out : z ∉ window a)
    (bz : Bound (window a) m Z B) (bg : Bound (window a) m G A)
    (u : ∀ t ∈ window a, Z t = (t-z) • G t + U)
    (p : ‖P‖ ≤ dim r) (s : ‖mix U P‖ ≤ dim r * |z-c|^(m+1)) :
    Bound (window a) m (quotient (fun t ↦ t-z) (fun t ↦ mix (Z t) (leftLine P z t)))
      (lineLeftCost m r A B) := by
  have k := (norm_sub_le (eye r) P).trans (add_le_add (eye_norm _) p)
  have b := (bg.mix_bound (constant_bound m p)).add (bz.mix_bound (constant_bound m k))
  have sm := bz.mix_bound (line_bounds ha h.center p m).1
  apply bound_remainder ha h out sm.smooth b s
  intro t ht
  dsimp only [leftLine, first]
  rw [mix_add, mix_smul, u t ht, add_mix, smul_mix, smul_add, add_right_comm]

theorem right_quotient (ha : 0 < a) (h : Closest a z c) (out : z ∉ window a)
    (by' : Bound (window a) m Y B) (bh : Bound (window a) m H A)
    (v : ∀ t ∈ window a, Y t = (t-z) • H t + V)
    (p : ‖P‖ ≤ dim r) (s : ‖mix (eye r-P) V‖ ≤ dim r * (√(b:ℝ)*K) * |z-c|^(m+1)) :
    Bound (window a) m (quotient (fun t ↦ t-z) (fun t ↦ mix (rightLine P z t) (Y t)))
      (lineRightCost m r b A B K) := by
  have k := (norm_sub_le (eye r) P).trans (add_le_add (eye_norm _) p)
  have u := ((constant_bound m k).mix_bound bh).add ((constant_bound m p).mix_bound by')
  have sm := (line_bounds ha h.center p m).2
  apply bound_remainder ha h out (sm.mix_bound by').smooth u s
  intro t ht
  dsimp only [rightLine, second]
  rw [add_mix, smul_mix, v t ht, mix_add, mix_smul, smul_add, add_right_comm]

end Submersion.Interval.Fractions
