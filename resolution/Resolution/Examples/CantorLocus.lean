module

public import Resolution.Analysis.Stratification
public import Resolution.Examples.LiePoisson
public import Resolution.Quadratic.Kernel
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Lie–Poisson families whose zeros form a Cantor set

For every closed set `K` of real numbers there is a smooth function `a ≥ 0` with the zero set `K`.
Let `K` be a Cantor set. Then `a` is flat on `K`. Consider the set of the points where all fields of
the quadratic-orbit module of the forms `x² + y² + a(s) z²` vanish. Near the points
`(s₀, (0, 0, z₀))` with `s₀ ∈ K` this set is not a countable union of locally connected sets, in
particular not of embedded smooth submanifolds. So it has no locally finite smooth stratification
there. The module consists of all smooth vertical fields that are tangent to the levels of the
quadratic form, and its resolution is the one for arbitrary `a` (Example 9.4 of the paper).
-/

@[expose] public section

noncomputable section

open Filter MvPolynomial Set Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

/-- **Smooth functions with a given zero set.** Every closed set of real numbers is the zero set of
a smooth function that is not negative. -/
theorem exists_smoothOn_zeros {K : Set ℝ} (hK : IsClosed K) :
    ∃ a : smoothOn (⊤ : Opens ℝ), (∀ s, 0 ≤ a.1 s) ∧ ∀ s, a.1 s = 0 ↔ (s : ℝ) ∈ K := by
  obtain ⟨f, supp, sf, rf⟩ := hK.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  refine ⟨⟨fun s ↦ f s, f, sf.contDiffOn, fun _ ↦ rfl⟩, fun s ↦ (rf ⟨s, rfl⟩).1, fun s ↦ ?_⟩
  rw [← not_iff_not, ← mem_compl_iff, ← supp]
  rfl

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

/-- A set of real numbers that contains the image of an injective map from the set of the binary
sequences is not countable. -/
private theorem cantorLocus_not_countable {f : (ℕ → Bool) → ℝ} (hf : Function.Injective f)
    {K : Set ℝ} (sub : range f ⊆ K) : ¬ K.Countable := by
  have : Uncountable (ℕ → Bool) := uncountable_iff_forall_not_surjective.mpr fun g hg ↦ by
    obtain ⟨n, hn⟩ := hg fun n ↦ !(g n n)
    simpa using congrFun hn n
  exact fun h ↦ not_countable_univ
    (MapsTo.countable_of_injOn (fun x _ ↦ sub (mem_range_self x)) hf.injOn h)

/-- There is a Cantor set on the real line: a compact set that is not empty, perfect and totally
disconnected. -/
theorem exists_perfect_totallyDisconnected :
    ∃ K : Set ℝ, IsCompact K ∧ Perfect K ∧ K.Nonempty ∧ IsTotallyDisconnected K := by
  obtain ⟨f, -, cont, inj⟩ := (PerfectSpace.univ_perfect ℝ).exists_nat_bool_injection univ_nonempty
  have emb := cont.isClosedEmbedding inj
  obtain ⟨K, hK, ne, sub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable
    emb.isClosed_range (cantorLocus_not_countable inj subset_rfl)
  have tot := emb.isEmbedding.isTotallyDisconnected_range.mpr inferInstance
  exact ⟨K, (isCompact_range cont).of_isClosed_subset hK.isClosed sub, hK, ne,
    fun t ht ↦ tot t (ht.trans sub)⟩

/-- A perfect set of real numbers is uncountable near each of its points. -/
theorem not_countable_inter_of_perfect {K U : Set ℝ} (hK : Perfect K) {s : ℝ} (hs : s ∈ K)
    (hU : U ∈ 𝓝 s) : ¬ (U ∩ K).Countable := by
  obtain ⟨t, ht, closed, sub⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨perf, ne⟩ :=
    hK.closure_nhds_inter s hs (mem_interior_iff_mem_nhds.mpr ht) isOpen_interior
  obtain ⟨f, hf, -, inj⟩ := perf.exists_nat_bool_injection ne
  have le : closure (interior t ∩ K) ⊆ t ∩ K :=
    closure_minimal (inter_subset_inter_left _ interior_subset) (closed.inter hK.isClosed)
  exact cantorLocus_not_countable inj (hf.trans (le.trans (inter_subset_inter_left _ sub)))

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

variable {a : smoothOn (⊤ : Opens ℝ)} {K : Set ℝ}

/-- The points where all fields of the module vanish, in coordinates. -/
private theorem cantorLocus_zeros (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ∈ K) (p : ℝ × Coord 3) :
    (∀ i j, quadraticField (liePoissonForm a) i j p = 0) ↔
      p.2 0 = 0 ∧ p.2 1 = 0 ∧ (p.1 ∈ K ∨ p.2 2 = 0) :=
  (liePoisson_zeros a ⟨p.1, trivial⟩ p.2).trans (by rw [ha])

/-- The points where all fields of the module vanish: the zero section, and the lines `x = y = 0`
over the zeros of `a`. -/
theorem liePoisson_zeroLocus (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ∈ K) :
    {p : ℝ × Coord 3 | ∀ i j, quadraticField (liePoissonForm a) i j p = 0} =
      {p | p.2 = 0} ∪ {p | p.1 ∈ K ∧ p.2 0 = 0 ∧ p.2 1 = 0} := by
  ext p
  have origin : p.2 = 0 ↔ p.2 0 = 0 ∧ p.2 1 = 0 ∧ p.2 2 = 0 := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp only [mem_ofPred_eq, mem_union, cantorLocus_zeros ha, origin]
  tauto

/-- **No countable union of locally connected sets.** Let the zeros of `a` form a perfect and
totally disconnected set `K`, for example a Cantor set, and let `s₀ ∈ K`. Then in no neighborhood of
a point `(s₀, (0, 0, z₀))` is the set of the points where all fields of the module vanish a
countable union of locally connected sets. -/
theorem liePoisson_no_countable_union (hK : Perfect K) (tot : IsTotallyDisconnected K)
    (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ∈ K) {s₀ : ℝ} (hs₀ : s₀ ∈ K) (z₀ : ℝ)
    {U : Set (ℝ × Coord 3)} (hU : U ∈ 𝓝 (s₀, (![0, 0, z₀] : Coord 3))) :
    ¬ ∃ S : ℕ → Set (ℝ × Coord 3), (∀ n, LocallyConnectedSpace (S n)) ∧
      ⋃ n, S n = {p ∈ U | ∀ i j, quadraticField (liePoissonForm a) i j p = 0} := by
  rintro ⟨S, loc, eq⟩
  obtain ⟨A, hA, B, hB, sub⟩ := mem_nhds_prod_iff.mp hU
  have line : Continuous fun z : ℝ ↦ (![0, 0, z] : Coord 3) := by fun_prop
  obtain ⟨z, nz, hz⟩ :=
    (dense_compl_singleton (0 : ℝ)).inter_nhds_nonempty (line.continuousAt hB)
  -- the zeros off the zero section project to `K`, and each set `S n` to a countable set
  let W : Set (ℝ × Coord 3) := {p | p.2 2 ≠ 0}
  have op : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have count (n : ℕ) : ((fun p : S n ↦ p.1.1) '' (Subtype.val ⁻¹' W)).Countable := by
    have := loc n
    have : LocallyConnectedSpace (Subtype.val ⁻¹' W : Set (S n)) :=
      (op.preimage continuous_subtypeVal).locallyConnectedSpace
    refine countable_image_of_locallyConnected tot (by fun_prop) fun p hp ↦ ?_
    have zero := (eq.le (mem_iUnion.mpr ⟨n, p.2⟩)).2
    exact ((cantorLocus_zeros ha p).mp zero).2.2.resolve_right hp
  refine not_countable_inter_of_perfect hK hs₀ hA ((countable_iUnion count).mono ?_)
  rintro s ⟨hs, sK⟩
  obtain ⟨n, hn⟩ := mem_iUnion.mp
    (eq.ge ⟨sub (mk_mem_prod hs hz), (cantorLocus_zeros ha _).mpr ⟨rfl, rfl, .inl sK⟩⟩)
  exact mem_iUnion.mpr ⟨n, ⟨_, hn⟩, nz, rfl⟩

/-- **No smooth stratification.** Let the zeros of `a` form a perfect and totally disconnected set
`K`, and let `s₀ ∈ K`. Then in no neighborhood of a point `(s₀, (0, 0, z₀))` is the set of the
points where all fields of the module vanish a countable union of embedded smooth submanifolds. So
this set has no locally finite smooth stratification near these points. -/
theorem liePoisson_no_stratification (hK : Perfect K) (tot : IsTotallyDisconnected K)
    (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ∈ K) {s₀ : ℝ} (hs₀ : s₀ ∈ K) (z₀ : ℝ)
    {U : Set (ℝ × Coord 3)} (hU : U ∈ 𝓝 (s₀, (![0, 0, z₀] : Coord 3))) :
    ¬ ∃ (S : ℕ → Set (ℝ × Coord 3)) (d : ℕ → ℕ) (T : ℕ → ℝ × Coord 3 → Submodule ℝ (ℝ × Coord 3)),
      (∀ n, IsSubmanifold (S n) (d n) (T n)) ∧
        ⋃ n, S n = {p ∈ U | ∀ i j, quadraticField (liePoissonForm a) i j p = 0} :=
  fun ⟨S, _, _, h, eq⟩ ↦ liePoisson_no_countable_union hK tot ha hs₀ z₀ hU
    ⟨S, fun n ↦ (h n).locallyConnectedSpace, eq⟩

/-- **The full module of tangent fields.** If the zeros of `a` form a totally disconnected set, then
the module consists of all smooth vertical fields that annihilate the form `x² + y² + a(s) z²`. -/
theorem mem_liePoisson_iff (tot : IsTotallyDisconnected K) (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ∈ K)
    (p : ℝ × Coord 3) {Y : ℝ × Coord 3 → ℝ × Coord 3} (sY : SmoothNear Y p) :
    (Y : Germ (𝓝 p) (ℝ × Coord 3)) ∈ quadraticModule (liePoissonForm a) p ↔
      ∀ᶠ x in 𝓝 p, (Y x).1 = 0 ∧
        fderiv ℝ (value (quadraticForm (liePoissonForm a))) x (Y x) = 0 := by
  refine mem_quadraticModule_iff (isSymm_liePoissonForm a) (corankLEOne_liePoissonForm a) ?_
    ⟨p.1, trivial⟩ p.2 sY
  have dense : Dense Kᶜ := by
    refine dense_iff_exists_between.mpr fun s t hst ↦ ?_
    by_contra! h
    refine (Ioo_infinite hst).nontrivial.not_subsingleton (tot _ (fun c hc ↦ ?_) isPreconnected_Ioo)
    exact by_contra fun hK ↦ (h c hK hc.1).not_gt hc.2
  simp only [det_liePoissonForm, ne_eq, ha]
  exact dense.preimage (⊤ : Opens ℝ).isOpen.isOpenMap_subtypeVal

/-- **The example with a Cantor set** (Example 9.4). There are a Cantor set `K` and a smooth
function `a ≥ 0` with the zero set `K`. All derivatives of `a` vanish on `K`, and near the points
`(s₀, (0, 0, z₀))` with `s₀ ∈ K` the set of the points where all fields of the module of the forms
`x² + y² + a(s) z²` vanish is not a countable union of locally connected sets. -/
theorem exists_liePoisson_cantor :
    ∃ (K : Set ℝ) (a : smoothOn (⊤ : Opens ℝ)), IsCompact K ∧ Perfect K ∧ K.Nonempty ∧
      IsTotallyDisconnected K ∧ (∀ s, 0 ≤ a.1 s) ∧ (∀ s, a.1 s = 0 ↔ (s : ℝ) ∈ K) ∧
      (∀ (n : ℕ), ∀ s ∈ K, iteratedDeriv n (fun t ↦ a.1 ⟨t, trivial⟩) s = 0) ∧
      ∀ s₀ ∈ K, ∀ z₀ : ℝ, ∀ U ∈ 𝓝 (s₀, (![0, 0, z₀] : Coord 3)),
        ¬ ∃ S : ℕ → Set (ℝ × Coord 3), (∀ n, LocallyConnectedSpace (S n)) ∧
          ⋃ n, S n = {p ∈ U | ∀ i j, quadraticField (liePoissonForm a) i j p = 0} := by
  obtain ⟨K, compact, hK, ne, tot⟩ := exists_perfect_totallyDisconnected
  obtain ⟨a, nonneg, ha⟩ := exists_smoothOn_zeros hK.isClosed
  refine ⟨K, a, compact, hK, ne, tot, nonneg, ha, ?_, fun s₀ hs₀ z₀ U hU ↦
    liePoisson_no_countable_union hK tot ha hs₀ z₀ hU⟩
  obtain ⟨g, sg, eg⟩ := a.2
  have eq : (fun t ↦ a.1 ⟨t, trivial⟩) = g := _root_.funext fun t ↦ (eg ⟨t, trivial⟩).symm
  rw [eq]
  exact iteratedDeriv_eq_zero_of_preperfect (contDiffOn_univ.mp sg) hK.preperfect
    fun s hs ↦ (eg ⟨s, trivial⟩).trans ((ha _).mpr hs)

end Resolution
