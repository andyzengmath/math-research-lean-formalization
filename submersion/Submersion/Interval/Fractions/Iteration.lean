module

public import Submersion.Interval.Fractions.Unit
public import Submersion.Interval.Rational.Pivot

/-!
# Uniform removal of a chain from uniform removal of one factor

At each stage the next target is the tail polynomial times the original
matrix. A column produced in that image has a pointwise preimage in the
original target, even at zeros shared by the two factors.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local

variable {a B K J : ℝ} {b q r m s n D E F : ℕ}
  {Z U : ℝ → Mat b r} {Y : ℝ → Mat r q} {W : ℝ → Mat b q}

theorem Frame.enlarge (p : Frame a m E K Z W) (d : E ≤ F) (l : K ≤ J) :
    Frame a m F J Z W := by
  obtain ⟨C, L, c, u, bc, bl, eq⟩ := p
  exact ⟨C, L, c.weaken d, u.weaken d, bc.weaken l, bl.weaken l, eq⟩

theorem Frame.transfer {g : ℝ → ℝ} (p : Frame a m E K U W)
    (lift : ∀ t ∈ window a, ∀ w : Fin r → ℝ, ∃ u : Fin r → ℝ, ∃ v : Fin q → ℝ,
      mix (U t) w = mix (Z t) u + mix (g t • W t) v) :
    Frame a m E K Z W := by
  obtain ⟨C, L, c, l, bc, bl, h⟩ := p
  refine ⟨C, L, c, l, bc, bl, fun t ht ↦ ⟨(h t ht).1, ?_⟩⟩
  intro w
  obtain ⟨u, v, hu⟩ := (h t ht).2 w
  obtain ⟨x, y, hx⟩ := lift t ht u
  exact ⟨x, g t • y + v, by rw [hu, hx, mix_add, mix_smul, smul_mix, add_assoc]⟩

theorem frame_one (z : Entries a D Z) (y : Entries a D Y)
    (bz : Bound (window a) m Z B) (by' : Bound (window a) m Y B)
    (eq : ∀ t ∈ window a, (1:ℝ) • W t = mix (Z t) (Y t)) :
    Frame a m D B Z W := by
  refine ⟨Z, Y, z, y, bz, by', fun t ht ↦ ⟨by simpa using eq t ht, ?_⟩⟩
  intro w
  exact ⟨w, 0, by rw [Rational.mix_zero, add_zero]⟩

/-- The derivative order is independent of the coefficient bound and degree. -/
def Removal (a : ℝ) (b q r : ℕ) (family : (ℝ → ℝ) → Prop) : Prop :=
  ∀ m : ℕ, ∃ s : ℕ, m ≤ s ∧ ∀ (D : ℕ) (B : ℝ), 0 ≤ B → ∃ E : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (f : ℝ → ℝ) (Z : ℝ → Mat b r) (Y : ℝ → Mat r q) (W : ℝ → Mat b q),
      family f → Entries a D Z → Entries a D Y →
      Bound (window a) s Z B → Bound (window a) s Y B → Bound (window a) s W B →
      (∀ t ∈ window a, f t • W t = mix (Z t) (Y t)) → Frame a m E K Z W

theorem remove_chain (ha : 0 < a) (step : Removal a b q r (Near a)) (n : ℕ) :
    Removal a b q r (Chain a n) := by
  induction n with
  | zero =>
    refine fun m ↦ ⟨m, le_rfl, fun D B p ↦ ⟨D, B, p, ?_⟩⟩
    intro f Z Y W c z y bz by' _ e
    cases c
    exact frame_one z y bz by' e
  | succ n ih =>
    intro m
    obtain ⟨u, mu, tail⟩ := ih m
    obtain ⟨s, us, first⟩ := step u
    have ms := mu.trans us
    obtain ⟨A, _, top⟩ := chain_jets ha s n
    refine ⟨s, ms, fun D B p ↦ ?_⟩
    have lb : B ≤ max B (2^s * A * B) := le_max_left _ _
    obtain ⟨E, K, _, take⟩ := first D _ (p.trans lb)
    have b' : B ≤ max B K := le_max_left _ _
    have k' : K ≤ max B K := le_max_right _ _
    obtain ⟨F, J, _, last⟩ := tail E _ (p.trans b')
    refine ⟨max D F, max B J, p.trans (le_max_left _ _), ?_⟩
    intro f Z Y W c z y bz by' bw e
    cases c with
    | one =>
      exact (frame_one z y (bz.lower ms) (by'.lower ms) e).enlarge
        (le_max_left _ _) (le_max_left _ _)
    | @step _ h g nf rest =>
      have bg := (top g rest).smul bw
      obtain ⟨U, R, regU, regR, bu, br, eq⟩ := take h Z Y (fun t ↦ g t • W t) nf z y
        (bz.weaken lb) (by'.weaken lb) (bg.weaken (le_max_right _ _))
        (fun t ht ↦ by rw [smul_smul, e t ht])
      have f := last g U R W rest regU regR (bu.weaken k') (br.weaken k')
        ((bw.lower us).weaken b') (fun t ht ↦ (eq t ht).1)
      exact (f.transfer (g := g) (fun t ht ↦ (eq t ht).2)).enlarge
        (le_max_right _ _) (le_max_right _ _)

end Submersion.Interval.Fractions
