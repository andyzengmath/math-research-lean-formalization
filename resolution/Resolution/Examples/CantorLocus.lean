module

public import Resolution.Analysis.Stratification
public import Resolution.Examples.LiePoisson
public import Resolution.Quadratic.Kernel
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Resolution.Analysis.Sphere

/-!
# Lie–Poisson families whose zeros form a Cantor set

Let the parameters form an open subset of a finite-dimensional space, and let `K` be the set of the
zeros of a smooth function `a`. Suppose that `K` is totally disconnected and has no isolated points,
for example that it is a Cantor set. Consider the set of the points where all fields of the
quadratic-orbit module of the forms `x² + y² + a(s) z²` vanish. Near the points `(s₀, (0, 0, z₀))`
with `s₀ ∈ K` this set is not a countable union of locally connected sets, in particular not of
embedded smooth submanifolds. So it has no locally finite smooth stratification there. The module
consists of all smooth vertical fields that are tangent to the levels of the quadratic form, and its
resolution is the one for arbitrary `a` (Example 9.4 of the paper).

Every closed subset `K` of a finite-dimensional space is the zero set of a smooth function `a ≥ 0`
that is flat on `K` (`exists_smoothOn_flat`), and every finite-dimensional space that is not zero
contains a Cantor set. So there are such families (`exists_liePoisson_cantor`).
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Set Topology TopologicalSpace
open scoped ContDiff
open Submersion.Division (FlatAlong)

namespace Resolution

/-- All derivatives of a smooth function that vanishes on a set without isolated points vanish on
this set. -/
theorem iteratedDeriv_eq_zero_of_preperfect {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {K : Set ℝ}
    (hK : Preperfect K) (zero : ∀ s ∈ K, a s = 0) (n : ℕ) : ∀ s ∈ K, iteratedDeriv n a s = 0 := by
  induction n with
  | zero => simpa using zero
  | succ n ih =>
    intro s hs
    have deriv : HasDerivAt (iteratedDeriv n a) (iteratedDeriv (n + 1) a s) s := by
      rw [iteratedDeriv_succ]
      exact (ha.differentiable_iteratedDeriv n (by simp) s).hasDerivAt
    by_contra ne
    obtain ⟨t, ht, h⟩ := ((accPt_iff_frequently_nhdsNE.mp (hK s hs)).and_eventually
      (deriv.eventually_ne ne)).exists
    exact h (ih t ht)

/-- **Flat functions with a given zero set.** Every closed subset `K` of a finite-dimensional space
is the zero set of a smooth function that is not negative and all of whose derivatives vanish on
`K`. -/
theorem exists_smoothOn_flat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsClosed K) :
    ∃ a : smoothOn (⊤ : Opens E), (∀ s, 0 ≤ a.1 s) ∧ (∀ s, a.1 s = 0 ↔ (s : E) ∈ K) ∧
      ∀ (n : ℕ), ∀ s ∈ K, iteratedFDeriv ℝ n (fun t ↦ a.1 ⟨t, trivial⟩) s = 0 := by
  obtain ⟨f, supp, sf, rf⟩ := hK.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have zero (s : E) : f s = 0 ↔ s ∈ K := by
    rw [← not_iff_not, ← mem_compl_iff, ← supp]
    rfl
  have flat : FlatAlong {0} expNegInvGlue := by
    rintro _ rfl n
    have acc : Preperfect (Iic (0 : ℝ)) :=
      isPreconnected_Iic.preperfect_of_nontrivial (Iic_infinite 0).nontrivial
    rw [← norm_eq_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_eq_zero]
    exact iteratedDeriv_eq_zero_of_preperfect expNegInvGlue.contDiff acc
      (fun t ht ↦ expNegInvGlue.zero_of_nonpos ht) n 0 self_mem_Iic
  have smooth : ContDiff ℝ ∞ (expNegInvGlue ∘ f) := expNegInvGlue.contDiff.comp sf
  exact ⟨⟨fun s ↦ expNegInvGlue (f s), _, smooth.contDiffOn, fun _ ↦ rfl⟩,
    fun s ↦ expNegInvGlue.nonneg _, fun s ↦ expNegInvGlue.zero_iff_nonpos.trans
      (((rf ⟨s, rfl⟩).1.ge_iff_eq').trans (zero s)),
    fun n s hs ↦ flatAlong_comp flat expNegInvGlue.contDiff sf (fun t ht ↦ (zero t).mpr ht) s hs n⟩

/-! ### Perfect sets -/

/-- A set that contains the image of an injective map from the set of the binary sequences is not
countable. -/
private theorem cantorLocus_not_countable {X : Type} {f : (ℕ → Bool) → X}
    (hf : Function.Injective f) {K : Set X} (sub : range f ⊆ K) : ¬ K.Countable := by
  have : Uncountable (ℕ → Bool) := uncountable_iff_forall_not_surjective.mpr fun g hg ↦ by
    obtain ⟨n, hn⟩ := hg fun n ↦ !(g n n)
    simpa using congrFun hn n
  exact fun h ↦ not_countable_univ
    (MapsTo.countable_of_injOn (fun x _ ↦ sub (mem_range_self x)) hf.injOn h)

/-- Every complete metric space that is separable, has no isolated points and is not empty contains
a Cantor set: a compact set that is not empty, perfect and totally disconnected. For example, this
holds for the real line. -/
theorem exists_perfect_totallyDisconnected (X : Type) [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [PerfectSpace X] [Nonempty X] :
    ∃ K : Set X, IsCompact K ∧ Perfect K ∧ K.Nonempty ∧ IsTotallyDisconnected K := by
  obtain ⟨f, -, cont, inj⟩ := (PerfectSpace.univ_perfect X).exists_nat_bool_injection univ_nonempty
  have emb := cont.isClosedEmbedding inj
  obtain ⟨K, hK, ne, sub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    emb.isClosed_range (cantorLocus_not_countable inj subset_rfl)
  have tot := emb.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  exact ⟨K, (isCompact_range cont).of_isClosed_subset hK.isClosed sub, hK, ne,
    fun t ht ↦ tot t (ht.trans sub)⟩

/-- Let `K` be a set without isolated points in a complete metric space, and let `K` be closed near
its point `s`. Then `K` is uncountable near `s`. -/
theorem not_countable_inter_of_preperfect {X : Type} [MetricSpace X] [CompleteSpace X]
    {K U : Set X} (hK : Preperfect K) {s : X} (hs : s ∈ K) (hU : U ∈ 𝓝 s)
    (closed : ∃ t ∈ 𝓝 s, IsClosed (t ∩ K)) : ¬ (U ∩ K).Countable := by
  obtain ⟨t, ht, ct⟩ := closed
  obtain ⟨r, hr, cr, sub⟩ := exists_mem_nhds_isClosed_subset hU
  let W := interior (t ∩ r)
  have sW : s ∈ W := mem_interior_iff_mem_nhds.mpr (inter_mem ht hr)
  obtain ⟨f, hf, -, inj⟩ :=
    (hK.open_inter isOpen_interior).perfect_closure.exists_nat_bool_injection
      (Nonempty.closure ⟨s, sW, hs⟩ : (closure (W ∩ K)).Nonempty)
  have le : closure (W ∩ K) ⊆ r ∩ (t ∩ K) :=
    closure_minimal (fun x hx ↦ ⟨(interior_subset hx.1).2, (interior_subset hx.1).1, hx.2⟩)
      (cr.inter ct)
  exact cantorLocus_not_countable inj (hf.trans fun x hx ↦ ⟨sub (le hx).1, (le hx).2.2⟩)

/-- A continuous map from a locally connected subset of a second countable space to a totally
disconnected set has a countable image. -/
theorem countable_image_of_locallyConnected {X Y : Type} [TopologicalSpace X]
    [SecondCountableTopology X] [TopologicalSpace Y] {S : Set X} [LocallyConnectedSpace S]
    {K : Set Y} (hK : IsTotallyDisconnected K) {f : X → Y} (hf : ContinuousOn f S)
    (maps : MapsTo f S K) : (f '' S).Countable := by
  -- `f` factors through the set of the connected components of `S`, which is countable
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.mpr hK
  have cont : Continuous (maps.restrict f S K) := hf.mapsToRestrict maps
  have : Countable (ConnectedComponents S) :=
    separableSpace_iff_countable.mp ConnectedComponents.isQuotientMap_coe.separableSpace
  refine (countable_range fun c ↦ (cont.connectedComponentsLift c : Y)).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(⟨x, hx⟩ : S), congrArg Subtype.val (cont.connectedComponentsLift_apply_coe _)⟩

/-- In a normed space that is not zero the complement of a totally disconnected set is dense. -/
theorem dense_compl_of_isTotallyDisconnected {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {K : Set E} (tot : IsTotallyDisconnected K) : Dense Kᶜ := by
  have := perfectSpace_of_module ℝ E
  refine Metric.dense_iff.mpr fun s r pos ↦ ?_
  by_contra h
  have sub : Metric.ball s r ⊆ K := fun x hx ↦ by_contra fun hK ↦ h ⟨x, hx, hK⟩
  obtain ⟨x, hx, ne⟩ := ((eventually_nhdsWithin_of_eventually_nhds
    (Metric.ball_mem_nhds s pos)).and (self_mem_nhdsWithin (s := {s}ᶜ))).exists
  exact ne (tot _ sub (convex_ball s r).isPreconnected hx (Metric.mem_ball_self pos))

/-! ### The points where all fields vanish -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {a : smoothOn V}
  {K : Set E}

/-- The points where all fields of the module vanish, in coordinates. -/
private theorem cantorLocus_zeros (ha : ∀ s : V, a.1 s = 0 ↔ (s : E) ∈ K) {p : E × Coord 3}
    (hp : p.1 ∈ V) : (∀ i j, quadraticField (liePoissonForm a) i j p = 0) ↔
      p.2 0 = 0 ∧ p.2 1 = 0 ∧ (p.1 ∈ K ∨ p.2 2 = 0) :=
  (liePoisson_zeros a ⟨p.1, hp⟩ p.2).trans (by rw [ha])

/-- The points where all fields of the module vanish: the zero section, and the lines `x = y = 0`
over the zeros of `a`. -/
theorem liePoisson_zeroLocus (ha : ∀ s : V, a.1 s = 0 ↔ (s : E) ∈ K) :
    {p : E × Coord 3 | p.1 ∈ V ∧ ∀ i j, quadraticField (liePoissonForm a) i j p = 0} =
      {p | p.1 ∈ V ∧ p.2 = 0} ∪ {p | p.1 ∈ V ∧ p.1 ∈ K ∧ p.2 0 = 0 ∧ p.2 1 = 0} := by
  ext p
  have origin : p.2 = 0 ↔ p.2 0 = 0 ∧ p.2 1 = 0 ∧ p.2 2 = 0 := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp only [mem_ofPred_eq, mem_union, origin, ← and_or_left]
  refine and_congr_right fun hp ↦ (cantorLocus_zeros ha hp).trans ?_
  tauto

/-- The set of the zeros of a smooth function on `V` is closed near each of its points. -/
private theorem cantorLocus_isClosed
    (ha : ∀ s : V, a.1 s = 0 ↔ (s : E) ∈ K) (s₀ : V) :
    ∃ t ∈ 𝓝 (s₀ : E), IsClosed (t ∩ K) := by
  obtain ⟨t, ht, ct, sub⟩ := exists_mem_nhds_isClosed_subset (V.isOpen.mem_nhds s₀.2)
  obtain ⟨g, sg, eg⟩ := a.2
  refine ⟨t, ht, ?_⟩
  have eq : t ∩ K = t ∩ g ⁻¹' {0} := by
    ext s
    refine and_congr_right fun hs ↦ ?_
    rw [mem_preimage, mem_singleton_iff, ← ha ⟨s, sub hs⟩, ← eg ⟨s, sub hs⟩]
  rw [eq]
  exact (sg.continuousOn.mono sub).preimage_isClosed_of_isClosed ct isClosed_singleton

/-- **No countable union of locally connected sets.** Let the parameters form an open subset `V` of
a finite-dimensional space. Let the zeros of `a` form a totally disconnected set `K` without
isolated points, for example a Cantor set, and let `s₀ ∈ K`. Then in no neighborhood of a point
`(s₀, (0, 0, z₀))` is the set of the points where all fields of the module vanish a countable union
of locally connected sets. -/
theorem liePoisson_no_countable_union [FiniteDimensional ℝ E] (hK : Preperfect K)
    (tot : IsTotallyDisconnected K) (ha : ∀ s : V, a.1 s = 0 ↔ (s : E) ∈ K) {s₀ : V}
    (hs₀ : (s₀ : E) ∈ K) (z₀ : ℝ) {U : Set (E × Coord 3)}
    (hU : U ∈ 𝓝 ((s₀ : E), (![0, 0, z₀] : Coord 3))) :
    ¬ ∃ S : ℕ → Set (E × Coord 3), (∀ n, LocallyConnectedSpace (S n)) ∧
      ⋃ n, S n = {p ∈ U | p.1 ∈ V ∧ ∀ i j, quadraticField (liePoissonForm a) i j p = 0} := by
  rintro ⟨S, loc, eq⟩
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.mp hU
  have line : Continuous fun z : ℝ ↦ (![0, 0, z] : Coord 3) := by fun_prop
  obtain ⟨z, nz, hz⟩ :=
    (dense_compl_singleton (0 : ℝ)).inter_nhds_nonempty (line.continuousAt hB)
  -- the zeros off the zero section project to `K`, and each set `S n` to a countable set
  let W : Set (E × Coord 3) := {p | p.2 2 ≠ 0}
  have op : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have count (n : ℕ) : ((fun p : S n ↦ p.1.1) '' (Subtype.val ⁻¹' W)).Countable := by
    have := loc n
    have : LocallyConnectedSpace (Subtype.val ⁻¹' W : Set (S n)) :=
      (op.preimage continuous_subtypeVal).locallyConnectedSpace
    refine countable_image_of_locallyConnected tot (by fun_prop) fun p hp ↦ ?_
    have zero := (eq.le (mem_iUnion.mpr ⟨n, p.2⟩)).2
    exact ((cantorLocus_zeros ha zero.1).mp zero.2).2.2.resolve_right hp
  refine not_countable_inter_of_preperfect hK hs₀ (inter_mem hA (V.isOpen.mem_nhds s₀.2))
    (cantorLocus_isClosed ha s₀) ((countable_iUnion count).mono ?_)
  rintro s ⟨⟨hs, sV⟩, sK⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp
    (eq.ge ⟨sub (mk_mem_prod hs hz), sV, (cantorLocus_zeros ha sV).mpr ⟨rfl, rfl, .inl sK⟩⟩)
  exact mem_iUnion.mpr ⟨n, ⟨_, hn⟩, nz, rfl⟩

/-- **No smooth stratification.** Let the parameters form an open subset `V` of a finite-dimensional
space. Let the zeros of `a` form a totally disconnected set `K` without isolated points, and let
`s₀ ∈ K`. Then in no neighborhood of a point `(s₀, (0, 0, z₀))` is the set of the points where all
fields of the module vanish a countable union of embedded smooth submanifolds. So this set has no
locally finite smooth stratification near these points. -/
theorem liePoisson_no_stratification [FiniteDimensional ℝ E] (hK : Preperfect K)
    (tot : IsTotallyDisconnected K) (ha : ∀ s : V, a.1 s = 0 ↔ (s : E) ∈ K) {s₀ : V}
    (hs₀ : (s₀ : E) ∈ K) (z₀ : ℝ) {U : Set (E × Coord 3)}
    (hU : U ∈ 𝓝 ((s₀ : E), (![0, 0, z₀] : Coord 3))) :
    ¬ ∃ (S : ℕ → Set (E × Coord 3)) (d : ℕ → ℕ) (T : ℕ → E × Coord 3 → Submodule ℝ (E × Coord 3)),
      (∀ n, IsSubmanifold (S n) (d n) (T n)) ∧
        ⋃ n, S n = {p ∈ U | p.1 ∈ V ∧ ∀ i j, quadraticField (liePoissonForm a) i j p = 0} :=
  fun ⟨S, _, _, h, eq⟩ ↦ liePoisson_no_countable_union hK tot ha hs₀ z₀ hU
    ⟨S, fun n ↦ (h n).locallyConnectedSpace, eq⟩

/-- **The full module of tangent fields.** If the space of the parameters is not zero and the zeros
of `a` form a totally disconnected set, then the module consists of all smooth vertical fields that
annihilate the form `x² + y² + a(s) z²`. -/
theorem mem_liePoisson_iff [FiniteDimensional ℝ E] [Nontrivial E] (tot : IsTotallyDisconnected K)
    (ha : ∀ s : V, a.1 s = 0 ↔ (s : E) ∈ K) (s : V) (y : Coord 3)
    {Y : E × Coord 3 → E × Coord 3} (sY : SmoothNear Y ((s : E), y)) :
    (Y : Germ (𝓝 ((s : E), y)) (E × Coord 3)) ∈ quadraticModule (liePoissonForm a) ((s : E), y) ↔
      ∀ᶠ x in 𝓝 ((s : E), y), (Y x).1 = 0 ∧
        fderiv ℝ (value (quadraticForm (liePoissonForm a))) x (Y x) = 0 := by
  refine mem_quadraticModule_iff (isSymm_liePoissonForm a) (corankLEOne_liePoissonForm a) ?_ s y sY
  simp only [det_liePoissonForm, ne_eq, ha]
  exact (dense_compl_of_isTotallyDisconnected tot).preimage V.isOpen.isOpenMap_subtypeVal

variable (E) in
/-- **The example with a Cantor set** (Example 9.4). Let the space `E` of the parameters be
finite-dimensional and not zero. There are a Cantor set `K` in `E` and a smooth function `a ≥ 0` on
`E` with the zero set `K` whose derivatives all vanish on `K`. Near the points `(s₀, (0, 0, z₀))`
with `s₀ ∈ K` the set of the points where all fields of the module of the forms `x² + y² + a(s) z²`
vanish is not a countable union of locally connected sets. -/
theorem exists_liePoisson_cantor [FiniteDimensional ℝ E] [Nontrivial E] :
    ∃ (K : Set E) (a : smoothOn (⊤ : Opens E)), IsCompact K ∧ Perfect K ∧ K.Nonempty ∧
      IsTotallyDisconnected K ∧ (∀ s, 0 ≤ a.1 s) ∧ (∀ s, a.1 s = 0 ↔ (s : E) ∈ K) ∧
      (∀ (n : ℕ), ∀ s ∈ K, iteratedFDeriv ℝ n (fun t ↦ a.1 ⟨t, trivial⟩) s = 0) ∧
      ∀ s₀ ∈ K, ∀ z₀ : ℝ, ∀ U ∈ 𝓝 (s₀, (![0, 0, z₀] : Coord 3)),
        ¬ ∃ S : ℕ → Set (E × Coord 3), (∀ n, LocallyConnectedSpace (S n)) ∧
          ⋃ n, S n = {p ∈ U | ∀ i j, quadraticField (liePoissonForm a) i j p = 0} := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have := perfectSpace_of_module ℝ E
  obtain ⟨K, compact, hK, ne, tot⟩ := exists_perfect_totallyDisconnected E
  obtain ⟨a, nonneg, ha, flat⟩ := exists_smoothOn_flat hK.isClosed
  exact ⟨K, a, compact, hK, ne, tot, nonneg, ha, flat, fun s₀ hs₀ z₀ U hU ↦ by
    simpa using liePoisson_no_countable_union hK.preperfect tot ha (s₀ := ⟨s₀, trivial⟩) hs₀ z₀ hU⟩

end Resolution
