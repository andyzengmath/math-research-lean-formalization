module

public import Submersion.Interval.Rational.Pivot
public import Submersion.Interval.Monic.Degree

/-!
# One controlled reduction and reconstruction

Compatibility of the smaller block follows first off the zeros of the
removed factor. Continuity suffices to extend the three identities to
the entire box. The image assertion uses the complementary projections.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Local.Rational

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {p d k s m : ℕ} {a B K J F : ℝ} {I : Set ℝ}
  {h q : ℝ → ℝ} {Z U : ℝ → Mat d p} {Y R : ℝ → Rows H p} {W : ℝ → Rows H d}
  {D E : ℝ → Mat p p}

structure Extraction (I : Set ℝ) (m : ℕ) (K : ℝ) (q : ℝ → ℝ)
    (Z : ℝ → Mat d p) (Y : ℝ → Rows H p) (D E : ℝ → Mat p p)
    (U : ℝ → Mat d p) (R : ℝ → Rows H p) : Prop where
  first : Bound I m D K
  second : Bound I m E K
  left : Bound I m U K
  right : Bound I m R K
  pivot : ∀ t ∈ I, Pivot (q t) (Y t) (D t) (E t)
  left_eq : ∀ t ∈ I, mix (Z t) (D t) = q t • U t
  right_eq : ∀ t ∈ I, mix (E t) (Y t) = q t • R t

def Solved (I : Set ℝ) (m : ℕ) (K : ℝ) (h : ℝ → ℝ) (Z : ℝ → Mat d p)
    (Y : ℝ → Rows H p) (W : ℝ → Rows H d) : Prop :=
  ∃ (A : ℝ → Mat p p) (C : ℝ → Mat d p) (G : ℝ → Mat p p) (L : ℝ → Rows H p),
    Bound I m A K ∧ Bound I m C K ∧ Bound I m G K ∧ Bound I m L K ∧
    ∀ t ∈ I, BlockFrame (h t) (Z t) (Y t) (W t) (A t) (C t) (G t) (L t)

theorem Solved.weaken (u : Solved I m K h Z Y W) (le : K ≤ J) : Solved I m J h Z Y W := by
  obtain ⟨A, C, G, L, ba, bc, bg, bl, eq⟩ := u
  exact ⟨A, C, G, L, ba.weaken le, bc.weaken le, bg.weaken le, bl.weaken le, eq⟩

theorem Solved.restrict (u : Solved I m K h Z Y W) {S : Set ℝ} (sub : S ⊆ I) :
    Solved S m K h Z Y W := by
  obtain ⟨A, C, G, L, ba, bc, bg, bl, eq⟩ := u
  exact ⟨A, C, G, L, ba.restrict sub, bc.restrict sub, bg.restrict sub, bl.restrict sub,
    fun t ht ↦ eq t (sub ht)⟩

theorem solved_one (bz : Bound I m Z B) (by' : Bound I m Y B)
    (com : ∀ t ∈ I, Compatible 1 (Z t) (Y t) (W t)) :
    Solved I m (max 1 B) (fun _ ↦ 1) Z Y W := by
  have e : Bound I m (fun _ ↦ eye p) (max 1 B) :=
    (constant_bound m (eye_norm p)).weaken (le_max_left _ _)
  refine ⟨_, Z, _, Y, e, bz.weaken (le_max_right _ _), e, by'.weaken (le_max_right _ _), ?_⟩
  intro t ht
  constructor
  · intro u w
    rw [eye_mix, eye_mix, one_smul]
  · intro u w
    rw [eye_mix, mix_add, ← at_mix, ← equation (com t ht), one_smul]
  · intro j
    have h : mix (Z t) (col (eye p) j) = col (Z t) j := by
      funext i
      simp [mix, eye, col, Pi.single_apply]
    refine ⟨col (eye p) j, 0, ?_, ?_⟩
    · funext i
      simp [atVector]
    · rw [h]
      funext i
      simp [atVector]

theorem from_puncture {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} {x : ℝ} (bf : Bound I m f B) (bg : Bound I s g J) (hx : x ∈ I)
    (eq : f =ᶠ[𝓝[≠] x] g) : f x = g x :=
  tendsto_nhds_unique_of_eventuallyEq (bf.smooth x hx).continuousAt.continuousWithinAt
    (bg.smooth x hx).continuousAt.continuousWithinAt eq

theorem Extraction.reduce (e : Extraction I m K q Z Y D E U R)
    (o : IsOpen I) (sq : Split a k q) (bh : Bound I s h F)
    (bz : Bound I s Z B) (by' : Bound I s Y B) (bw : Bound I s W B)
    (com : ∀ t ∈ I, Compatible (q t*h t) (Z t) (Y t) (W t)) (x) (hx : x ∈ I) :
    Reduced (h x) (Z x) (Y x) (W x) (D x) (E x) (U x) (R x) := by
  have nh : ∀ᶠ t in 𝓝[≠] x, Reduced (h t) (Z t) (Y t) (W t) (D t) (E t) (U t) (R t) := by
    filter_upwards [sq.near x,
      eventually_nhdsWithin_of_eventually_nhds (o.eventually_mem hx)] with t nz ht
    exact reduce_off nz (e.pivot t ht) (e.left_eq t ht) (e.right_eq t ht) (com t ht)
  have eq := from_puncture (bh.smul bw) (e.left.mix_bound e.right) hx
    (nh.mono fun _ r ↦ equation r.compatible)
  refine ⟨from_puncture (e.left.mix_bound e.second) bz hx (nh.mono fun _ r ↦ r.left),
    from_puncture (e.first.mix_bound e.right) by' hx (nh.mono fun _ r ↦ r.right), ?_⟩
  intro w i
  have v := congrArg (fun T ↦ atVector T w) eq
  simp only [at_smul, at_mix] at v
  exact congrFun v i

def restoreCost (p m : ℕ) (K J : ℝ) :=
  max J (max (productCost m p K J) (productCost m p J K))

theorem Extraction.restore (e : Extraction I s K q Z Y D E U R) (le : m ≤ s)
    (red : ∀ t ∈ I, Reduced (h t) (Z t) (Y t) (W t) (D t) (E t) (U t) (R t))
    (u : Solved I m J h U R W) :
    Solved I m (restoreCost p m K J) (fun t ↦ q t*h t) Z Y W := by
  obtain ⟨A, C, G, L, ba, bc, bg, bl, fr⟩ := u
  have left := (e.first.lower le).mix_bound ba
  have right := bg.mix_bound (e.second.lower le)
  exact ⟨_, C, _, L, left.weaken ((le_max_left _ _).trans (le_max_right _ _)),
    bc.weaken (le_max_left _ _), right.weaken ((le_max_right _ _).trans (le_max_right _ _)),
    bl.weaken (le_max_left _ _), fun t ht ↦ Rational.restore (e.pivot t ht) (red t ht) (fr t ht)⟩

end Submersion.Interval.Local.Rational
