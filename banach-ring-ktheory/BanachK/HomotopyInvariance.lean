module

public import BanachK.FilteredInjectivity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Interval
public import Mathlib.Topology.UnitInterval

/-!
# Homotopy invariance of `K₋₁`

For a complete normed ring `E`, the inclusion of the constant functions induces an isomorphism
`K₋₁(E) → K₋₁(C([0,1], E))` (`KNegOne.bijective_map_constHom`). This is the first part of
Theorem B.5. It follows that the maps induced by `D → C([0,1], E) → E` do not depend on the point of
evaluation (`KNegOne.map_evalHom_comp`).

If the compact sets `K 0 ⊇ K 1 ⊇ …` shrink to a point `p`, then the rings of functions on them
approximate `E`, by evaluation at `p` (`approxColimit_of_antitone`). Injectivity of `K₋₁` along
approximate colimits therefore shows that a class in `K₋₁(C([0,1], E))` is constant near every point
(`KNegOne.exists_map_restrictHom_eq`). A partition of `[0,1]` and the Mayer–Vietoris argument for
split squares (`KNegOne.eq_zero_of_split`) finish the proof.
-/

@[expose] public section

namespace BanachK

open CategoryTheory

section Hom

variable (X : Type*) [TopologicalSpace X] (E : Type*) [Ring E] [TopologicalSpace E]
  [IsTopologicalRing E]

/-- The constant functions. -/
def constHom : E →+* C(X, E) where
  toFun := ContinuousMap.const X
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {X}

/-- Evaluation at a point. -/
def evalHom (t : X) : C(X, E) →+* E := FunLike.evalRingHom C(X, E) t

variable {Y : Type*} [TopologicalSpace Y]

/-- Precomposition with a continuous map. -/
def compHom (φ : C(X, Y)) : C(Y, E) →+* C(X, E) where
  toFun f := f.comp φ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Restriction of functions to a subspace. -/
abbrev restrictHom (s : Set X) : C(X, E) →+* C(s, E) := compHom E (.subtypeVal s)

/-- Restriction of functions from a subspace to a smaller subspace. -/
abbrev inclusionHom {s t : Set X} (h : s ⊆ t) : C(t, E) →+* C(s, E) := compHom E (.inclusion h)

/-- Classes of constant functions stay constant under precomposition. -/
theorem KNegOne.map_compHom_constHom (φ : C(X, Y)) (x : KNegOne E) :
    KNegOne.map (compHom E φ) (KNegOne.map (constHom Y E) x) = KNegOne.map (constHom X E) x :=
  KNegOne.map_map _ _ x

/-- Evaluation after precomposition. -/
theorem KNegOne.map_evalHom_compHom (φ : C(X, Y)) (t : X) (x : KNegOne C(Y, E)) :
    KNegOne.map (evalHom E t) (KNegOne.map (compHom E φ) x) = KNegOne.map (evalHom E (φ t)) x :=
  KNegOne.map_map _ _ x

/-- Evaluation is a left inverse of the inclusion of the constant functions. -/
theorem KNegOne.map_evalHom_constHom (t : X) (x : KNegOne E) :
    KNegOne.map (evalHom E t) (KNegOne.map (constHom X E) x) = x :=
  (KNegOne.map_map _ _ x).trans (KNegOne.map_id x)

/-- Restriction to a subspace in two steps. -/
theorem KNegOne.map_inclusionHom_restrictHom {s t : Set X} (h : s ⊆ t) (x : KNegOne C(X, E)) :
    KNegOne.map (inclusionHom E h) (KNegOne.map (restrictHom E t) x) =
      KNegOne.map (restrictHom E s) x :=
  KNegOne.map_map _ _ x

end Hom

section Intervals

variable {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  (E : Type*) [Ring E] [TopologicalSpace E] [IsTopologicalRing E]

/-- A continuous function on `[a, c]` is a pair of continuous functions on `[a, b]` and `[b, c]`
which agree at `b`. -/
theorem pullbackSquare_Icc {a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    PullbackSquare (inclusionHom E (Set.Icc_subset_Icc_right hbc))
      (inclusionHom E (Set.Icc_subset_Icc_left hab))
      (evalHom E (⟨b, Set.right_mem_Icc.2 hab⟩ : Set.Icc a b))
      (evalHom E (⟨b, Set.left_mem_Icc.2 hbc⟩ : Set.Icc b c)) where
  comm _ := rfl
  exists_lift f g h := by
    have : Fact (a ≤ b) := ⟨hab⟩
    have : Fact (b ≤ c) := ⟨hbc⟩
    exact ⟨f.concat g, ContinuousMap.concat_comp_IccInclusionLeft h,
      ContinuousMap.concat_comp_IccInclusionRight h⟩
  ext f g h₁ h₂ := by
    ext ⟨y, hy⟩
    rcases le_total y b with hb | hb
    · exact DFunLike.congr_fun h₁ ⟨y, hy.1, hb⟩
    · exact DFunLike.congr_fun h₂ ⟨y, hb, hy.2⟩

/-- A class in `K₋₁` of a ring of functions which vanishes on `[a, b]` and on `[b, c]` vanishes on
`[a, c]`. -/
theorem KNegOne.map_restrictHom_Icc_eq_zero {a b c : α} (hab : a ≤ b) (hbc : b ≤ c)
    (x : KNegOne C(α, E)) (h₁ : KNegOne.map (restrictHom E (Set.Icc a b)) x = 0)
    (h₂ : KNegOne.map (restrictHom E (Set.Icc b c)) x = 0) :
    KNegOne.map (restrictHom E (Set.Icc a c)) x = 0 := by
  refine KNegOne.eq_zero_of_split (pullbackSquare_Icc E hab hbc) (constHom _ E) (fun _ ↦ rfl) _
    ?_ ?_
  · rwa [KNegOne.map_inclusionHom_restrictHom]
  · rwa [KNegOne.map_inclusionHom_restrictHom]

end Intervals

section LocallyConstant

open scoped Topology

variable {X : Type*} [TopologicalSpace X] (E : Type*) [NormedRing E]

/-- Let `K 0 ⊇ K 1 ⊇ …` be compact sets which contain `p`, such that every neighbourhood of `p`
contains some `K n`. The rings of functions on the sets `K n`, with the restriction maps,
approximate `E` by evaluation at `p`. -/
theorem approxColimit_of_antitone {p : X} {K : ℕ → Set X} [∀ n, CompactSpace (K n)]
    (hK : Antitone K) (hp : ∀ n, p ∈ K n) (hb : ∀ U ∈ 𝓝 p, ∃ n, K n ⊆ U) :
    ApproxColimit (J := ℕ) (fun n ↦ C(K n, E)) (fun _ _ φ ↦ inclusionHom E (hK (leOfHom φ)))
      (fun n ↦ evalHom E ⟨p, hp n⟩) where
  map_map _ _ _ _ _ _ := rfl
  to_map _ _ _ _ := rfl
  norm_map_le _ _ _ f :=
    (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun _ ↦ f.norm_coe_le_norm _
  norm_to_le _ f := f.norm_coe_le_norm _
  exists_near b ε hε := ⟨0, constHom _ E b, by
    change ‖b - b‖ < ε
    rwa [sub_self, norm_zero]⟩
  exists_norm_lt {i} f ε hf := by
    obtain ⟨U, hU, hUf⟩ := (mem_nhds_subtype _ _ _).1
      ((isOpen_lt f.continuous.norm continuous_const).mem_nhds hf)
    obtain ⟨m, hm⟩ := hb U hU
    exact ⟨max i m, homOfLE (le_max_left i m), (ContinuousMap.norm_lt_iff _
      ((norm_nonneg _).trans_lt hf)).2 fun y ↦ hUf (hm (hK (le_max_right i m) y.property))⟩

/-- Let `X` be a locally compact first countable space and `E` a complete normed ring. A class in
`K₋₁(C(X, E))` is constant near every point: on every subspace of a small neighbourhood it is the
constant class given by its value at any point of the subspace. -/
theorem KNegOne.exists_map_restrictHom_eq [LocallyCompactSpace X] [FirstCountableTopology X]
    [CompleteSpace E] (x : KNegOne C(X, E)) (p : X) :
    ∃ U ∈ 𝓝 p, ∀ s ⊆ U, ∀ q ∈ s, KNegOne.map (restrictHom E s) x =
      KNegOne.map (constHom s E) (KNegOne.map (evalHom E q) x) := by
  obtain ⟨K, hK, hb⟩ := (compact_basis_nhds p).exists_antitone_subbasis
  have (n : ℕ) : CompactSpace (K n) := isCompact_iff_compactSpace.1 (hK n).2
  have h := approxColimit_of_antitone E hb.antitone (fun n ↦ mem_of_mem_nhds (hK n).1)
    fun _ hU ↦ hb.mem_iff.1 hU
  obtain ⟨m, φ, hm⟩ := h.exists_kNegOne_map_eq_zero (i := 0)
    (KNegOne.map (restrictHom E _) x - KNegOne.map (constHom _ E) (KNegOne.map (evalHom E p) x))
    (by rw [map_sub, KNegOne.map_evalHom_compHom, KNegOne.map_evalHom_constHom]; exact sub_self _)
  rw [map_sub, KNegOne.map_inclusionHom_restrictHom, KNegOne.map_compHom_constHom,
    sub_eq_zero] at hm
  refine ⟨K m, (hK m).1, fun s hs q hq ↦ ?_⟩
  have key : KNegOne.map (restrictHom E s) x =
      KNegOne.map (constHom s E) (KNegOne.map (evalHom E p) x) := by
    rw [← KNegOne.map_inclusionHom_restrictHom E hs, hm, KNegOne.map_compHom_constHom]
  have hq' : KNegOne.map (evalHom E q) x = KNegOne.map (evalHom E p) x := by
    have h := congrArg (KNegOne.map (evalHom E (⟨q, hq⟩ : s))) key
    rwa [KNegOne.map_evalHom_compHom, KNegOne.map_evalHom_constHom] at h
  rw [key, hq']

end LocallyConstant

variable (E : Type*) [NormedRing E] [CompleteSpace E]

/-- A class in `K₋₁(C([0,1], E))` which vanishes at `0` is zero. -/
theorem KNegOne.eq_zero_of_map_evalHom_zero (x : KNegOne C(unitInterval, E))
    (hx : KNegOne.map (evalHom E 0) x = 0) : x = 0 := by
  choose U hU hloc using KNegOne.exists_map_restrictHom_eq E x
  obtain ⟨t, ht₀, ht, ⟨n, hn⟩, hcov⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun p ↦ interior (U p)) (fun _ ↦ isOpen_interior)
    (fun p _ ↦ Set.mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (hU p)⟩)
  -- the class vanishes on the initial interval `[0, t k]` for every `k`
  have key : ∀ k, KNegOne.map (restrictHom E (Set.Icc 0 (t k))) x = 0 := by
    intro k
    induction k with
    | zero =>
      have h : restrictHom E (Set.Icc 0 (t 0)) = (constHom _ E).comp (evalHom E 0) := by
        ext f ⟨y, hy⟩
        obtain rfl : y = 0 := le_antisymm (hy.2.trans ht₀.le) hy.1
        rfl
      rw [h, ← KNegOne.map_map, hx, map_zero]
    | succ k ih =>
      have hk : KNegOne.map (evalHom E (t k)) x = 0 := by
        have h := congrArg (KNegOne.map (evalHom E
          (⟨t k, unitInterval.nonneg', le_rfl⟩ : Set.Icc 0 (t k)))) ih
        rwa [map_zero, KNegOne.map_evalHom_compHom] at h
      obtain ⟨p, hp⟩ := hcov k
      refine KNegOne.map_restrictHom_Icc_eq_zero E unitInterval.nonneg' (ht k.le_succ) x ih ?_
      rw [hloc p _ (hp.trans interior_subset) (t k) (Set.left_mem_Icc.2 (ht k.le_succ)), hk,
        map_zero]
  -- the interval `[0, t n]` is all of `[0, 1]`
  let ι : C(unitInterval, Set.Icc (0 : unitInterval) (t n)) :=
    ⟨fun y ↦ ⟨y, unitInterval.nonneg', (hn n le_rfl).symm ▸ unitInterval.le_one'⟩, by fun_prop⟩
  have h := congrArg (KNegOne.map (compHom E ι)) (key n)
  rw [map_zero, KNegOne.map_map] at h
  exact (KNegOne.map_id x).symm.trans h

/-- **Homotopy invariance of `K₋₁`.** For a complete normed ring `E`, the inclusion of the constant
functions induces an isomorphism `K₋₁(E) → K₋₁(C([0,1], E))`. -/
theorem KNegOne.bijective_map_constHom :
    Function.Bijective (KNegOne.map (constHom unitInterval E)) := by
  refine ⟨Function.LeftInverse.injective (KNegOne.map_evalHom_constHom E 0), fun x ↦
    ⟨KNegOne.map (evalHom E 0) x, (sub_eq_zero.1 ?_).symm⟩⟩
  refine KNegOne.eq_zero_of_map_evalHom_zero E _ ?_
  rw [map_sub, KNegOne.map_evalHom_constHom, sub_self]

/-- The map on `K₋₁` induced by `D → C([0,1], E) → E` does not depend on the point at which one
evaluates. In particular the two ends of a homotopy induce the same map. -/
theorem KNegOne.map_evalHom_comp {D : Type*} [Ring D] (H : D →+* C(unitInterval, E))
    (s t : unitInterval) :
    KNegOne.map ((evalHom E s).comp H) = KNegOne.map ((evalHom E t).comp H) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨y, hy⟩ := (KNegOne.bijective_map_constHom E).2 (KNegOne.map H x)
  rw [← KNegOne.map_map, ← KNegOne.map_map, ← hy, KNegOne.map_evalHom_constHom,
    KNegOne.map_evalHom_constHom]

end BanachK
