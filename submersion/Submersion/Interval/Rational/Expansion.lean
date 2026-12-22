module

public import Submersion.Interval.Rational.Small

/-!
# Uniform affine residues of matrix products modulo a quadratic

The affine part is recorded in coordinates centered at the real part of
the root. Its two coefficients can be multiplied using the relation
x² = −b² modulo the quadratic.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {a z b A B : ℝ} {m n p d : ℕ} {f : ℝ → V} {c l : V}

structure Expansion (a z b : ℝ) (m : ℕ) (B : ℝ) (f : ℝ → V) (c l : V) : Prop where
  total : Bound (box (2*a)) m f B
  const : ‖c‖ ≤ B
  lin : ‖l‖ ≤ B
  quotient : ∃ g, Bound (box (2*a)) m g B ∧
    ∀ t ∈ box (2*a), f t = quad z b t • g t + (c + (t-z) • l)

theorem Expansion.lower (e : Expansion a z b m B f c l) (le : n ≤ m) :
    Expansion a z b n B f c l := by
  obtain ⟨g, bg, hg⟩ := e.quotient
  exact ⟨e.total.lower le, e.const, e.lin, g, bg.lower le, hg⟩

theorem Expansion.weaken (e : Expansion a z b m B f c l) (le : B ≤ A) :
    Expansion a z b m A f c l := by
  obtain ⟨g, bg, hg⟩ := e.quotient
  exact ⟨e.total.weaken le, e.const.trans le, e.lin.trans le, g, bg.weaken le, hg⟩

theorem affine_repr (r : ℝ → V) (h : Below 2 r) (z t : ℝ) :
    r t = r z + (t-z) • deriv r z := by
  cases h with
  | succ c lo =>
    cases lo with
    | succ d last =>
      cases last with
      | zero =>
        simp only [smul_zero, add_zero]
        have hd := (((hasDerivAt_id' z).smul_const d).const_add c).deriv
        rw [hd, one_smul]
        module

theorem expansions (ha : a ∈ Ioo (0:ℝ) (1/4)) (m : ℕ) (p : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ box a, ∀ b ∈ Ioo (0:ℝ) a,
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : ℝ → V), Bound (box (2*a)) (m+3) f B →
        ∃ c l, Expansion a z b (m+1) K f c l := by
  obtain ⟨K, k, use⟩ := quadratic_division ha (m+1) p
  refine ⟨max B K, k.trans (le_max_right _ _), ?_⟩
  intro z hz b hb V _ _ _ f bf
  obtain ⟨g, r, bg, br, lr, e⟩ := use z b hz hb V f bf
  have center : z ∈ box (2*a) := box_mono (by linarith [ha.1]) hz
  have c : ‖r z‖ ≤ K := by simpa using br.jets.2 z center 0 (Nat.zero_le _)
  have l : ‖deriv r z‖ ≤ K := by simpa using br.jets.2 z center 1 (by omega)
  exact ⟨r z, deriv r z, (bf.lower (by omega)).weaken (le_max_left _ _),
    c.trans (le_max_right _ _), l.trans (le_max_right _ _), g, bg.weaken (le_max_right _ _),
    fun t ht ↦ (e t ht).trans (congrArg (_ + ·) (affine_repr r lr z t))⟩

def realPart (b : ℝ) (P Q : Mat d p) (u v : Fin p → V) := mix P u - b^2 • mix Q v

def imagPart (P Q : Mat d p) (u v : Fin p → V) := mix P v + mix Q u

def expense (m p : ℕ) (A B : ℝ) :=
  productCost m p A B + productCost m p (Local.linearCost m A) B + productCost m p A B

variable {Z : ℝ → Mat d p} {Y : ℝ → Fin p → V} {P Q : Mat d p} {u v : Fin p → V}

theorem Expansion.product (ha : a ∈ Ioo (0:ℝ) (1/4)) (hz : z ∈ box a)
    (e : Expansion a z b m A Z P Q) (f : Expansion a z b m B Y u v) :
    ∃ g, Bound (box (2*a)) m g (expense m p A B) ∧
      ∀ t ∈ box (2*a), mix (Z t) (Y t) = quad z b t • g t +
        (realPart b P Q u v + (t-z) • imagPart P Q u v) := by
  obtain ⟨l, bl, el⟩ := e.quotient
  obtain ⟨r, br, er⟩ := f.quotient
  have pair := (affine_bound ha hz m e.const e.lin).mix_bound br
  have ll : Bound (box (2*a)) m (fun _ ↦ mix Q v) (productCost m p A B) :=
    (constant_bound m e.lin).mix_bound (constant_bound m f.lin)
  refine ⟨_, ((bl.mix_bound f.total).add pair).add ll, ?_⟩
  intro t ht
  simp only [el t ht, er t ht, realPart, imagPart, mix_add, add_mix, smul_mix, mix_smul, quad]
  module

end Submersion.Interval.Local.Rational
