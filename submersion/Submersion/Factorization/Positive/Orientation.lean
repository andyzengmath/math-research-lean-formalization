module

public import Submersion.Factorization.Gram
public import Submersion.Factorization.Positive.Testing

/-!
# Choosing the sign of a Hilbert square root

The two choices over a point can be distinguished by the sign of their inner
product. Fix one value at an anchor and extend it across each half interval.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Positive

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I U V : Set ℝ} {G : ℝ → H →L[ℝ] H} {w v : ℝ → H}

namespace Root

theorem neg (a : Root U G w) : Root U G (fun t ↦ -w t) := by
  refine ⟨a.op, a.original, a.smooth.neg, fun x hx ↦ neg_ne_zero.mpr (a.nz x hx), ?_⟩
  intro x hx e
  simp [a.eq x hx, inner_neg_left]

theorem congr (a : Root U G w) (e : EqOn v w U) : Root U G v :=
  ⟨a.op, a.original, a.smooth.congr (fun _ h ↦ e h), fun x hx ↦ by rw [e hx]; exact a.nz x hx,
    fun x hx y ↦ by rw [e hx, a.eq x hx]⟩

theorem union (a : Root U G w) (b : Root V G w) : Root (U ∪ V) G w :=
  ⟨a.op.union b.op, a.original.union_of_isOpen b.original a.op b.op,
    a.smooth.union_of_isOpen b.smooth a.op b.op, fun x hx ↦ hx.elim (a.nz x) (b.nz x),
    fun x hx ↦ hx.elim (a.eq x) (b.eq x)⟩

theorem sign (a : Root U G w) (b : Root V G v) {x} (hx : x ∈ U ∩ V) :
    w x = v x ∨ w x = -v x := by
  have p := real_inner_self_pos.mpr (a.nz x hx.1)
  have eq := (a.eq _ hx.1 (w x)).symm.trans (b.eq _ hx.2 (w x))
  have sqeq := (a.probe_eq hx.1 (w x)).symm.trans (b.probe_eq hx.2 (w x))
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sqeq with e | e
  · rw [← e] at eq
    exact Or.inl ((smul_right_inj p.ne').mp eq)
  · rw [← neg_eq_iff_eq_neg.mpr e, neg_smul, ← smul_neg] at eq
    exact Or.inr ((smul_right_inj p.ne').mp eq)

theorem agree (a : Root U G w) (b : Root V G v) (cu : U.OrdConnected)
    (cv : V.OrdConnected) {x} (hx : x ∈ U ∩ V) (e : w x = v x) : EqOn v w (U ∩ V) := by
  have h : ContinuousOn (fun t ↦ ⟪w t, v t⟫_ℝ) (U ∩ V) :=
    (a.smooth.continuousOn.mono inter_subset_left).inner
      (b.smooth.continuousOn.mono inter_subset_right)
  intro y hy
  rcases a.sign b hy with f | f
  · exact f.symm
  have neg : ⟪w y, v y⟫_ℝ ≤ 0 := by
    rw [f, inner_neg_left]
    exact neg_nonpos.mpr real_inner_self_nonneg
  have pos : 0 ≤ ⟪w x, v x⟫_ℝ := by rw [e]; exact real_inner_self_nonneg
  obtain ⟨t, ht, z⟩ := (cu.inter cv).isPreconnected.intermediate_value hy hx h
    (show (0 : ℝ) ∈ Icc ⟪w y, v y⟫_ℝ ⟪w x, v x⟫_ℝ from ⟨neg, pos⟩)
  have nz := real_inner_self_pos.mpr (b.nz t ht.2)
  change ⟪w t, v t⟫_ℝ = 0 at z
  rcases a.sign b ht with p | p
  · exact (nz.ne' (p ▸ z)).elim
  · rw [p, inner_neg_left, neg_eq_zero] at z
    exact (nz.ne' z).elim

theorem align (a : Root U G w) (b : Root V G v) (cu : U.OrdConnected)
    (cv : V.OrdConnected) {x} (hx : x ∈ U ∩ V) : ∃ m, Root V G m ∧ EqOn m w (U ∩ V) := by
  rcases a.sign b hx with e | e
  · exact ⟨v, b, a.agree b cu cv hx e⟩
  · exact ⟨_, b.neg, a.agree b.neg cu cv hx e⟩

theorem glue (a : Root U G w) (b : Root V G v) (cu : U.OrdConnected)
    (cv : V.OrdConnected) {x} (hx : x ∈ U ∩ V) : ∃ m, Root (U ∪ V) G m := by
  classical
  obtain ⟨k, c, e⟩ := a.align b cu cv hx
  let m (y : ℝ) := if y ∈ U then w y else k y
  have u : EqOn m w U := fun _ h ↦ ite_eq_left h
  have t : EqOn m k V := by
    intro y hy
    by_cases h : y ∈ U
    · exact (u h).trans (e ⟨h, hy⟩).symm
    · exact ite_eq_right h
  exact ⟨m, (a.congr u).union (c.congr t)⟩

end Root

theorem local_root (g : PositiveCurve I G) (x : ℝ) (hx : x ∈ I \ {0}) :
    ∃ U w, x ∈ U ∧ U.OrdConnected ∧ Root U G w := by
  obtain ⟨v, hv, eq⟩ := g.rank _ hx
  let r := probe v ∘ G
  have pos : 0 < r x := by
    change 0 < ⟪v, G x v⟫_ℝ
    rw [eq, real_inner_smul_right]
    exact mul_pos (real_inner_self_pos.mpr hv) (real_inner_self_pos.mpr hv)
  have op := g.op.sdiff (isClosed_singleton (x := (0 : ℝ)))
  have sr : ContDiffOn ℝ ∞ r (I \ {0}) := (probe v).contDiff.comp_contDiffOn g.smooth
  have near : {t | 0 < r t} ∈ 𝓝 x :=
    (sr.continuousOn.continuousAt (op.mem_nhds hx)).eventually (lt_mem_nhds pos)
  obtain ⟨l, u, hx', sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (op.mem_nhds hx) near)
  have s : Ioo l u ⊆ I \ {0} := fun t ht ↦ (sub ht).1
  have p (t) (ht : t ∈ Ioo l u) : 0 < r t := (sub ht).2
  let w (t) := (√(r t))⁻¹ • G t v
  have sw : ContDiffOn ℝ ∞ w (Ioo l u) :=
    (((sr.mono s).sqrt fun t h ↦ (p t h).ne').inv
      fun t h ↦ (Real.sqrt_pos.mpr (p t h)).ne').smul
      ((g.smooth.mono s).clm_apply contDiffOn_const)
  have root (t) (ht : t ∈ Ioo l u) :
      w t ≠ 0 ∧ ∀ y, G t y = ⟪w t, y⟫_ℝ • w t := by
    obtain ⟨a, ha, e⟩ := g.rank _ (s ht)
    have z : r t = ⟪a, v⟫_ℝ^2 := by
      change ⟪v, G t v⟫_ℝ = _
      rw [e, real_inner_smul_right, real_inner_comm a v, sq]
    have h : 0 < ⟪a, v⟫_ℝ^2 := z ▸ p t ht
    have nz : ⟪a, v⟫_ℝ ≠ 0 := fun e ↦ by simp [e] at h
    dsimp only [w]
    rw [z, Real.sqrt_sq_eq_abs, e]
    rcases lt_or_gt_of_ne nz with n | n
    · rw [abs_of_neg n, inv_neg, neg_smul, inv_smul_smul₀ nz]
      exact ⟨neg_ne_zero.mpr ha, fun y ↦ by simp [e, inner_neg_left]⟩
    · rw [abs_of_pos n, inv_smul_smul₀ nz]
      exact ⟨ha, e⟩
  exact ⟨_, w, hx', ordConnected_Ioo, isOpen_Ioo, g.smooth.mono s, sw,
    fun t ht ↦ (root t ht).1, fun t ht ↦ (root t ht).2⟩

theorem interval_root (g : PositiveCurve I G) (op : IsOpen U) (cu : U.OrdConnected)
    (sub : U ⊆ I \ {0}) : ∃ w, Root U G w := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, op, contDiffOn_empty, contDiffOn_empty, by simp, by simp⟩
  obtain ⟨V, v, hv, cv, b⟩ := local_root g _ (sub hx)
  let P (y z : ℝ) := ∃ T w, y ∈ T ∧ z ∈ T ∧ T.OrdConnected ∧ Root T G w
  have loc (y) (hy : y ∈ U) : ∀ᶠ z in 𝓝[U] y, P y z := by
    obtain ⟨T, w, ht, ct, a⟩ := local_root g _ (sub hy)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (a.op.mem_nhds ht)] with z hz
    exact ⟨T, w, ht, hz, ct, a⟩
  have tr (y z t) (_ : y ∈ U) (_ : z ∈ U) (_ : t ∈ U) : P y z → P z t → P y t := by
    rintro ⟨A, a, hy, hz, ca, p⟩ ⟨B, d, h, ht, cd, q⟩
    obtain ⟨m, hm⟩ := p.glue q ca cd (x := z) ⟨hz, h⟩
    exact ⟨A ∪ B, m, Or.inl hy, Or.inr ht,
      (ca.isPreconnected.union z hz h cd.isPreconnected).ordConnected, hm⟩
  have sym (y z) (_ : y ∈ U) (_ : z ∈ U) : P y z → P z y := by
    rintro ⟨T, w, hy, hz, a⟩
    exact ⟨T, w, hz, hy, a⟩
  have anchored (y) (hy : y ∈ U) :
      ∃ T w, x ∈ T ∧ y ∈ T ∧ T.OrdConnected ∧ Root T G w ∧ w x = v x := by
    obtain ⟨T, w, ht, h, ct, a⟩ := cu.isPreconnected.induction₂ P loc tr sym hx hy
    obtain ⟨m, p, e⟩ := b.align a cv ct (x := x) ⟨hv, ht⟩
    exact ⟨T, m, ht, h, ct, p, e ⟨hv, ht⟩⟩
  choose! T w ht hy c a e using anchored
  let m (y : ℝ) := w y y
  refine ⟨m, op, g.smooth.mono sub, ?_, fun y h ↦ (a y h).nz _ (hy y h),
    fun y h ↦ (a y h).eq _ (hy y h)⟩
  intro y h
  apply ContDiffAt.contDiffWithinAt
  apply ((a y h).smooth.contDiffAt ((a y h).op.mem_nhds (hy y h))).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds h, (a y h).op.mem_nhds (hy y h)] with z hz ht'
  exact (a y h).agree (a z hz) (c y h) (c z hz) (x := x) ⟨ht y h, ht z hz⟩
    ((e y h).trans (e z hz).symm) ⟨ht', hy z hz⟩

theorem punctured_root (g : PositiveCurve I G) : ∃ w, Root (I \ {0}) G w ∧ w 0 = 0 := by
  obtain ⟨a, ha⟩ := interval_root g (g.op.inter (isOpen_Ioi (a := 0)))
    (g.interval.inter ordConnected_Ioi) fun _ h ↦ ⟨h.1, ne_of_gt h.2⟩
  obtain ⟨b, hb⟩ := interval_root g (g.op.inter (isOpen_Iio (a := 0)))
    (g.interval.inter ordConnected_Iio) fun _ h ↦ ⟨h.1, ne_of_lt h.2⟩
  let w (x : ℝ) := if 0 < x then a x else if x < 0 then b x else 0
  have p : EqOn w a (I ∩ Ioi 0) := fun _ h ↦ ite_eq_left h.2
  have n : EqOn w b (I ∩ Iio 0) := fun y h ↦ by
    have lt : y < 0 := h.2
    simp [w, lt, lt.not_gt]
  have eq : I \ {0} = (I ∩ Ioi 0) ∪ (I ∩ Iio 0) := by
    ext x
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_union, mem_inter_iff, mem_Ioi, mem_Iio]
    grind
  exact ⟨w, eq.symm ▸ (ha.congr p).union (hb.congr n), by simp [w]⟩

end Submersion.Factorization.Positive
