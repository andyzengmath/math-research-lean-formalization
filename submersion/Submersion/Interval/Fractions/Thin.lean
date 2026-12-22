module

public import Submersion.Interval.Fractions.Radius

/-!
# Two successive linear removals for a thin pair

If the imaginary part is sufficiently small at the input order, the
multiplier (t-z)²/q(t) has controlled derivatives. Apply it to the
right block and use the real theorem twice.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Polynomial

variable {a z c β ρ : ℝ} {b q r : ℕ}

def Repeated (a : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ z : ℝ, |z| ≤ a+1 ∧ f = fun t ↦ (t-z)^2

theorem two_lines (ha : 0 < a) : Removal a b q r (Repeated a) := by
  intro m
  obtain ⟨u, mu, tail⟩ := real_lines (b := b) (q := q) (r := r) ha m
  obtain ⟨s, us, first⟩ := real_lines (b := b) (q := q) (r := r) ha u
  obtain ⟨A, _, top⟩ := near_jets ha s
  refine ⟨s, mu.trans us, fun D B p ↦ ?_⟩
  have lb : B ≤ max B (2^s * A * B) := le_max_left _ _
  obtain ⟨E, K, _, take⟩ := first D _ (p.trans lb)
  have b' : B ≤ max B K := le_max_left _ _
  have k' : K ≤ max B K := le_max_right _ _
  obtain ⟨F, J, pj, last⟩ := tail E _ (p.trans b')
  refine ⟨F, J, pj, ?_⟩
  rintro _ Z Y W ⟨z, hz, rfl⟩ l y bz by' bw e
  let f := fun t : ℝ ↦ t-z
  have lin : Lines a f := ⟨z, hz, rfl⟩
  have bg := (top f (.linear z hz)).smul bw
  obtain ⟨U, R, regU, regR, bu, br, eq⟩ := take f Z Y (fun t ↦ f t • W t) lin l y
    (bz.weaken lb) (by'.weaken lb) (bg.weaken (le_max_right _ _))
    (fun t ht ↦ by rw [smul_smul, ← sq]; exact e t ht)
  have frame := last f U R W lin regU regR (bu.weaken k') (br.weaken k')
    ((bw.lower us).weaken b') (fun t ht ↦ (eq t ht).1)
  exact frame.transfer (g := f) fun t ht ↦ (eq t ht).2

def adjust (z β x : ℝ) := (x-z)^2 / quad z β x

theorem adjust_regular (p : 0 < β) : Regular a 2 (adjust z β) := by
  let P : ℝ[X] := (X-C z)^2
  have d : P.natDegree ≤ 2 := by simp [P, natDegree_pow]
  refine ⟨P, P+C (β^2), d, by rwa [natDegree_add_C], fun x _ ↦ ?_⟩
  constructor
  · simpa [P, quad] using (quad_pos z p x).ne'
  simp only [P, eval_add, eval_pow, eval_sub, eval_X, eval_C]
  exact EventuallyEq.rfl

def adjustCost (m : ℕ) := 1 + 2^m * recipCost m * 1

theorem adjust_bound (h : Radius a z c β ρ) {m : ℕ} (small : β ≤ ρ^(m+2)) :
    Bound (window a) m (adjust z β) (adjustCost m) := by
  have p := h.pos
  have le := h.imag.trans h.high
  have k : ‖β^2‖ ≤ 1 * ρ^(m+2) := by
    rw [Real.norm_of_nonneg (sq_nonneg _), one_mul, sq]
    exact (mul_le_of_le_one_left p.le le).trans small
  have diff := absorb_pair h.pos h.positive h.high h.low (constant_bound m k)
  have eq : adjust z β = fun t ↦ (1:ℝ) - reciprocal z β t • β^2 := by
    funext t
    rw [adjust, reciprocal, smul_eq_mul]
    have n := (quad_pos z p t).ne'
    field_simp
    unfold quad
    ring
  rw [eq]
  exact (constant_bound m (by simp : ‖(1:ℝ)‖ ≤ 1)).sub diff

def PairOrder (a : ℝ) (b q r m s : ℕ) (test : ℝ → ℝ → Prop) : Prop :=
  ∀ (D : ℕ) (B : ℝ), 0 ≤ B → ∃ E : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (z c β ρ : ℝ) (Z : ℝ → Mat b r) (Y : ℝ → Mat r q) (W : ℝ → Mat b q),
      Radius a z c β ρ → test β ρ → Entries a D Z → Entries a D Y →
      Bound (window a) s Z B → Bound (window a) s Y B → Bound (window a) s W B →
      (∀ t ∈ window a, quad z β t • W t = mix (Z t) (Y t)) → Frame a m E K Z W

theorem thin_pair (ha : 0 < a) (m : ℕ) :
    ∃ s, m ≤ s ∧ PairOrder a b q r m s (fun β ρ ↦ β ≤ ρ^(s+2)) := by
  obtain ⟨s, ms, run⟩ := two_lines (b := b) (q := q) (r := r) ha m
  refine ⟨s, ms, fun D B pb ↦ ?_⟩
  have le : B ≤ max B (2^s*adjustCost s*B) := le_max_left _ _
  obtain ⟨E, K, pk, solve⟩ := run (2+D) _ (pb.trans le)
  refine ⟨E, K, pk, ?_⟩
  intro z c β ρ Z Y W h small l y bz by' bw eq
  refine solve _ Z _ W ⟨z, h.center.center, rfl⟩ (l.weaken (by omega))
    (Entries.multiply (adjust_regular h.pos) y) (bz.weaken le)
    (((adjust_bound h small).smul by').weaken (le_max_right _ _)) (bw.weaken le) ?_
  intro t ht
  rw [mix_smul, ← eq t ht, smul_smul, adjust, div_mul_cancel₀ _ (quad_pos z h.pos t).ne']

end Submersion.Interval.Fractions
