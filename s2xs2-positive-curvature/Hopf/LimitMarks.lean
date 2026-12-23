import Hopf.LimitAffine
import Hopf.LimitAngles
import Hopf.LimitMultiplicity

/-! # Angular periods and the two marked circles of a Cheeger torus -/

noncomputable section

namespace Hopf.Ambient.Cheeger.Parametric.Comparison

def torus (m : Vec) : Set E := {p | unitSphereProduct p ∧ aligned m p}

/-- The integer multiples of a full turn. -/
def anglePeriods : Set ℝ := {s | ∃ n : ℤ, s = n * (2 * Real.pi)}

theorem torus_cover {m : Vec} {p q : E} (hm : dot m m = 1) (hp : p ∈ torus m)
    (hq : q ∈ torus m) : ∃ a b : ℝ, angularLine p m a b 1 = q := by
  obtain ⟨a, ha⟩ := spin_cover hm hp.1.1 hq.1.1 hp.2.1 hq.2.1
  obtain ⟨b, hb⟩ := spin_cover hm hp.1.2 hq.1.2 hp.2.2 hq.2.2
  exact ⟨a, b, Prod.ext (by simpa [angularLine] using ha) (by simpa [angularLine] using hb)⟩

theorem torus_range {m : Vec} {p : E} (hm : dot m m = 1) (hp : p ∈ torus m) :
    Set.range (fun z : ℝ × ℝ ↦ angularLine p m z.1 z.2 1) = torus m := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact angular_valid hp.1 hp.2 _ _ _
  · intro hq
    obtain ⟨a, b, hab⟩ := torus_cover hm hp hq
    exact ⟨(a, b), hab⟩

theorem torus_return_iff {m : Vec} {p : E} (hm : dot m m = 1) (hp : p ∈ torus m)
    (a b : ℝ) : angularLine p m a b 1 = p ↔ a ∈ anglePeriods ∧ b ∈ anglePeriods := by
  change (spin m (1 * a) p.1, spin m (1 * b) p.2) = (p.1, p.2) ↔ _
  simp only [one_mul, Prod.mk.injEq, spin_period hm hp.1.1 hp.2.1, spin_period hm hp.1.2 hp.2.2]
  rfl

/-- All translations of the parameter plane preserving the angular parametrization. -/
theorem torus_period_lattice {m : Vec} {p : E} (hm : dot m m = 1) (hp : p ∈ torus m) :
    {d | Function.Periodic (fun z : ℝ × ℝ ↦ angularLine p m z.1 z.2 1) d} =
      anglePeriods ×ˢ anglePeriods := by
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_prod]
  rw [← torus_return_iff hm hp]
  constructor
  · intro h
    simpa [angularLine, spin_zero] using h 0
  · intro h z
    have add : angularLine p m (z + d).1 (z + d).2 1 =
        angularLine (angularLine p m d.1 d.2 1) m z.1 z.2 1 := by
      simp [angularLine, spin_add]
    exact add.trans (by rw [h])

/-- The positive and negative diagonal base points lie in the same torus. -/
theorem marked_bases_mem {m x : Vec} (hx : dot x x = 1) (hmx : dot m x = 0) :
    (x, x) ∈ torus m ∧ (x, -x) ∈ torus m := by
  have hu : dot (-x) (-x) = 1 := by simpa [dot] using hx
  have ho : dot m (-x) = 0 := calc
    dot m (-x) = -dot m x := by dsimp [dot]; ring
    _ = 0 := by rw [hmx, neg_zero]
  exact ⟨⟨⟨hx, hx⟩, hmx, hmx⟩, ⟨⟨hx, hu⟩, hmx, ho⟩⟩

theorem diagonal_circle_eq {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (hmx : dot m x = 0) :
    {q ∈ torus m | q.1 = q.2} = Set.range (angularLine (x, x) m 1 1) := by
  ext q
  constructor
  · rintro ⟨hq, he⟩
    obtain ⟨s, hs⟩ := spin_cover hm hx hq.1.1 hmx hq.2.1
    exact ⟨s, Prod.ext (by simpa [angularLine] using hs)
      (by simpa [angularLine] using hs.trans he)⟩
  · rintro ⟨s, rfl⟩
    exact ⟨angular_valid ⟨hx, hx⟩ ⟨hmx, hmx⟩ 1 1 s, rfl⟩

theorem antidiagonal_circle_eq {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (hmx : dot m x = 0) :
    {q ∈ torus m | q.1 = -q.2} = Set.range (angularLine (x, -x) m 1 1) := by
  ext q
  constructor
  · rintro ⟨hq, he⟩
    obtain ⟨s, hs⟩ := spin_cover hm hx hq.1.1 hmx hq.2.1
    exact ⟨s, Prod.ext (by simpa [angularLine] using hs)
      (by simp [angularLine, hs, he])⟩
  · rintro ⟨s, rfl⟩
    have hp := (marked_bases_mem hx hmx).2
    exact ⟨angular_valid hp.1 hp.2 1 1 s, by simp [angularLine]⟩

theorem torus_diagonal {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (hmx : dot m x = 0) :
    {q ∈ torus m | Diagonal q} =
        Set.range (angularLine (x, x) m 1 1) ∪ Set.range (angularLine (x, -x) m 1 1) ∧
      Disjoint (Set.range (angularLine (x, x) m 1 1)) (Set.range (angularLine (x, -x) m 1 1)) := by
  rw [← diagonal_circle_eq hm hx hmx, ← antidiagonal_circle_eq hm hx hmx]
  constructor
  · ext q
    change (_ ∧ (_ ∨ _)) ↔ (_ ∧ _) ∨ (_ ∧ _)
    tauto
  · apply Set.disjoint_left.mpr
    rintro q ⟨hq, hpos⟩ ⟨_, hneg⟩
    have hz : q.1 = 0 := neg_eq_self.mp ((congrArg Neg.neg hpos).trans hneg.symm)
    have hu := hq.1.1
    rw [hz] at hu
    norm_num [dot] at hu

/-- Both marked circles are instances of the common angular velocity at a torus point. -/
theorem common_speed_periods {m : Vec} {p : E} (hm : dot m m = 1) (hp : p ∈ torus m) :
    {s | Function.Periodic (angularLine p m 1 1) s} = anglePeriods := by
  ext s
  have ret : angularLine p m 1 1 s = p ↔ s ∈ anglePeriods := by
    simpa only [angularLine, mul_one, one_mul, and_self] using torus_return_iff hm hp s s
  change Function.Periodic _ s ↔ _
  rw [← ret]
  constructor
  · intro h
    simpa only [zero_add, angular_zero] using h 0
  · intro h u
    rw [add_comm u s, angular_shift, h]

theorem common_speed_primitive_period {m : Vec} {p : E} (hm : dot m m = 1) (hp : p ∈ torus m) :
    IsLeast {s : ℝ | 0 < s ∧ Function.Periodic (angularLine p m 1 1) s} (2 * Real.pi) := by
  have per := Set.ext_iff.mp (common_speed_periods hm hp)
  have ht : 0 < 2 * Real.pi := by positivity
  refine ⟨⟨ht, (per _).mpr ⟨1, by simp⟩⟩, ?_⟩
  rintro s ⟨hs, hs'⟩
  obtain ⟨n, rfl⟩ := (per _).mp hs'
  have hpos : 0 < (n : ℝ) := (mul_pos_iff_of_pos_right ht).mp hs
  have hn : 0 < n := by exact_mod_cast hpos
  exact le_mul_of_one_le_left ht.le (by exact_mod_cast (show (1 : ℤ) ≤ n by omega))

theorem marked_circle_periods {m x : Vec} (hm : dot m m = 1) (hx : dot x x = 1)
    (hmx : dot m x = 0) :
    {s | Function.Periodic (angularLine (x, x) m 1 1) s} = anglePeriods ∧
      {s | Function.Periodic (angularLine (x, -x) m 1 1) s} = anglePeriods := by
  obtain ⟨hpos, hneg⟩ := marked_bases_mem hx hmx
  exact ⟨common_speed_periods hm hpos, common_speed_periods hm hneg⟩

theorem angular_range_connected (p : E) (m : Vec) (a b : ℝ) :
    IsConnected (Set.range (angularLine p m a b)) :=
  isConnected_range (angular_smooth p m a b).continuous

end Hopf.Ambient.Cheeger.Parametric.Comparison
