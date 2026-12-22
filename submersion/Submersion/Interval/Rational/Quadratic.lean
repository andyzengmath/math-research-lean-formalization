module

public import Submersion.Interval.Rational.Choice

/-!
# Removing a positive quadratic with uniform control

The loss is fixed before the input bound. Only the affine residues
enter the matrix choice, so the process also applies to the smooth
quotients from earlier steps.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {d p : ℕ} {a B : ℝ}

def quadOrder (m : ℕ) := (m+3)*2 + 3

theorem extract_quadratic (choice : MatrixChoice d p)
    (ha : a ∈ Ioo (0:ℝ) (1/4)) (m : ℕ) (pos : 0 ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H],
    ∀ z ∈ box a, ∀ b ∈ Ioo (0:ℝ) a,
    ∀ (Z : ℝ → Mat d p) (Y : ℝ → Rows H p) (T : ℝ → Rows H d),
      Bound (box (2*a)) (quadOrder m) Z B → Bound (box (2*a)) (quadOrder m) Y B →
      Bound (box (2*a)) (quadOrder m) T B →
      (∀ t ∈ box (2*a), mix (Z t) (Y t) = quad z b t • T t) →
      ∃ D E U R, Extraction (box (2*a)) m K (quad z b) Z Y D E U R := by
  let n := (m+3)*2
  obtain ⟨A, pa, expand⟩ := expansions ha n pos
  let J := max A (B + expense (n+1) p A A)
  have aj : A ≤ J := le_max_left _ _
  obtain ⟨K, k, choose⟩ := choice J (pa.trans aj)
  let C := Triple.cost m K
  let U := expense m p A C + smallCost m K
  let V := expense m p C A + smallCost m K
  let F := max C (max U V)
  have cf : C ≤ F := le_max_left _ _
  have kf : K ≤ F := (le_max_left _ _).trans cf
  refine ⟨F, k.trans kf, ?_⟩
  intro H _ _ _ z hz b hb Z Y T bz by' bt eq
  obtain ⟨P, Q, e⟩ := expand z hz b hb _ Z bz
  obtain ⟨u, v, f⟩ := expand z hz b hb _ Y by'
  have s := small_product ha hz hb e f (bt.lower (by unfold quadOrder n; omega)) eq
  have le : b ≤ 1 := by linarith [hb.2, ha.2]
  obtain ⟨D, E, bd, be, de, l, r⟩ := choose H b hb.1 le (m+3) P Q u v
    (e.const.trans aj) (e.lin.trans aj) (f.const.trans aj) (f.lin.trans aj)
    (s.weaken hb.1.le (le_max_right _ _))
  have left := Triple.expand bd ha hz hb m
  have right := Triple.expand be ha hz hb m
  have lower : m ≤ n+1 := by unfold n; omega
  obtain ⟨L, bl, el⟩ := divide_product ha hz hb (e.lower lower) left k l
  obtain ⟨R, br, er⟩ := divide_product ha hz hb right (f.lower lower) k r
  exact ⟨_, _, L, R, left.total.weaken cf, right.total.weaken cf,
    bl.weaken ((le_max_left _ _).trans (le_max_right _ _)),
    br.weaken ((le_max_right _ _).trans (le_max_right _ _)),
    fun t _ ↦ pivot_of_product _ (quad_pos z hb.1 t).ne' (de (t-z)), el, er⟩

end Submersion.Interval.Local.Rational
