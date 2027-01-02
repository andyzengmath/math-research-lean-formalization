module

public import Resolution.Analysis.Stratification
public import Resolution.Quadratic.Corank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The stratification of the family of corank two

The common zeros of the fields of the forms `x² + a(s) y²` on `ℝ³`, where `a` vanishes exactly for
`s ≤ 0`, are the set `Z = {x = 0, s ≤ 0} ∪ {x = y = 0}`. The space `ℝ × ℝ³` has a Whitney
stratification with five strata: the complement of `Z` and four strata with the union `Z`. All
strata are relatively open subsets of linear subspaces, given by linear equations and inequalities
(Proposition 9.6 of the paper).
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff

namespace Resolution

/-- The strata of `ℝ × ℝ³` with the coordinates `(s, (x, y, z))`: the complement of the set
`{x = 0, s ≤ 0} ∪ {x = y = 0}`, and the parts `{x = 0, s < 0}`, `{x = s = 0, y ≠ 0}`,
`{x = y = 0, s > 0}` and `{x = y = s = 0}` of this set. The strata need not be connected: the
stratum `{x = s = 0, y ≠ 0}` has two components. -/
def degenerateStratum : Fin 5 → Set (ℝ × Coord 3) :=
  ![{p : ℝ × Coord 3 | p.2 0 ≠ 0 ∨ 0 < p.1 ∧ p.2 1 ≠ 0},
    {p : ℝ × Coord 3 | p.2 0 = 0 ∧ p.1 < 0},
    {p : ℝ × Coord 3 | p.2 0 = 0 ∧ p.1 = 0 ∧ p.2 1 ≠ 0},
    {p : ℝ × Coord 3 | p.2 0 = 0 ∧ p.2 1 = 0 ∧ 0 < p.1},
    {p : ℝ × Coord 3 | p.2 0 = 0 ∧ p.2 1 = 0 ∧ p.1 = 0}]

/-- The tangent spaces of the strata: the whole space and the subspaces `{x = 0}`, `{x = s = 0}`,
`{x = y = 0}` and `{x = y = s = 0}`. -/
def degenerateTangent : Fin 5 → Submodule ℝ (ℝ × Coord 3) :=
  let s : ℝ × Coord 3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Coord 3)
  let x : ℝ × Coord 3 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (0 : Fin 3) : Coord 3 →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Coord 3)
  let y : ℝ × Coord 3 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (1 : Fin 3) : Coord 3 →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Coord 3)
  ![⊤, LinearMap.ker x, LinearMap.ker x ⊓ LinearMap.ker s, LinearMap.ker x ⊓ LinearMap.ker y,
    LinearMap.ker x ⊓ LinearMap.ker y ⊓ LinearMap.ker s]

/-- The dimension of the kernel of a surjective linear map to `ℝᵏ`. -/
private theorem whitney_finrank {k : ℕ} (φ : ℝ × Coord 3 →ₗ[ℝ] Fin k → ℝ)
    (surj : Function.Surjective φ) {L : Submodule ℝ (ℝ × Coord 3)} (h : ∀ p, p ∈ L ↔ φ p = 0) :
    Module.finrank ℝ L + k = 4 := by
  obtain rfl : L = LinearMap.ker φ := Submodule.ext fun p ↦ (h p).trans LinearMap.mem_ker.symm
  have := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj, finrank_top, Module.finrank_fin_fun, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fin_fun] at this
  lia

/-- The tangent spaces of the strata have the dimensions `4, 3, 2, 2, 1`. -/
theorem finrank_degenerateTangent (i : Fin 5) :
    Module.finrank ℝ (degenerateTangent i) = (![4, 3, 2, 2, 1] : Fin 5 → ℕ) i := by
  let s : ℝ × Coord 3 →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (Coord 3)
  let x : ℝ × Coord 3 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (0 : Fin 3) : Coord 3 →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Coord 3)
  let y : ℝ × Coord 3 →ₗ[ℝ] ℝ :=
    (LinearMap.proj (1 : Fin 3) : Coord 3 →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Coord 3)
  have h₁ := whitney_finrank (L := degenerateTangent 1) (LinearMap.pi ![x])
    (fun w ↦ ⟨(0, ![w 0, 0, 0]), funext fun a ↦ by fin_cases a; rfl⟩)
    (by simp [degenerateTangent, funext_iff, x])
  have h₂ := whitney_finrank (L := degenerateTangent 2) (LinearMap.pi ![x, s])
    (fun w ↦ ⟨(w 1, ![w 0, 0, 0]), funext fun a ↦ by fin_cases a <;> rfl⟩)
    (by simp [degenerateTangent, funext_iff, x, s])
  have h₃ := whitney_finrank (L := degenerateTangent 3) (LinearMap.pi ![x, y])
    (fun w ↦ ⟨(0, ![w 0, w 1, 0]), funext fun a ↦ by fin_cases a <;> rfl⟩)
    (by simp [degenerateTangent, funext_iff, x, y])
  have h₄ := whitney_finrank (L := degenerateTangent 4) (LinearMap.pi ![x, y, s])
    (fun w ↦ ⟨(w 2, ![w 0, w 1, 0]), funext fun a ↦ by fin_cases a <;> rfl⟩)
    (by simp [degenerateTangent, funext_iff, Fin.forall_fin_succ, x, y, s, and_assoc])
  fin_cases i
  · exact (finrank_top ℝ (ℝ × Coord 3)).trans (by simp)
  exacts [Nat.add_right_cancel h₁, Nat.add_right_cancel h₂, Nat.add_right_cancel h₃,
    Nat.add_right_cancel h₄]

/-- The complement of the zeros is open. -/
private theorem whitney_isOpen : IsOpen (degenerateStratum 0) :=
  (isOpen_ne_fun (by fun_prop) continuous_const).union
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))

/-- Every stratum is the intersection of an open set and of its tangent space. -/
theorem degenerateStratum_eq_inter (i : Fin 5) :
    ∃ U : Set (ℝ × Coord 3), IsOpen U ∧
      degenerateStratum i = U ∩ (degenerateTangent i : Set (ℝ × Coord 3)) := by
  fin_cases i
  · exact ⟨_, whitney_isOpen, (Set.inter_univ _).symm⟩
  · exact ⟨{p | p.1 < 0}, isOpen_lt continuous_fst continuous_const, Set.ext fun p ↦ and_comm⟩
  · refine ⟨{p | p.2 1 ≠ 0}, isOpen_ne_fun (by fun_prop) continuous_const, Set.ext fun p ↦ ?_⟩
    exact and_assoc.symm.trans and_comm
  · refine ⟨{p | 0 < p.1}, isOpen_lt continuous_const continuous_fst, Set.ext fun p ↦ ?_⟩
    exact and_assoc.symm.trans and_comm
  · refine ⟨Set.univ, isOpen_univ, Set.ext fun p ↦ ?_⟩
    exact ⟨fun h ↦ ⟨trivial, and_assoc.mpr h⟩, fun h ↦ and_assoc.mp h.2⟩

/-- Membership in the strata. -/
theorem mem_degenerateStratum (p : ℝ × Coord 3) :
    (p ∈ degenerateStratum 0 ↔ p.2 0 ≠ 0 ∨ 0 < p.1 ∧ p.2 1 ≠ 0) ∧
      (p ∈ degenerateStratum 1 ↔ p.2 0 = 0 ∧ p.1 < 0) ∧
      (p ∈ degenerateStratum 2 ↔ p.2 0 = 0 ∧ p.1 = 0 ∧ p.2 1 ≠ 0) ∧
      (p ∈ degenerateStratum 3 ↔ p.2 0 = 0 ∧ p.2 1 = 0 ∧ 0 < p.1) ∧
      (p ∈ degenerateStratum 4 ↔ p.2 0 = 0 ∧ p.2 1 = 0 ∧ p.1 = 0) :=
  ⟨.rfl, .rfl, .rfl, .rfl, .rfl⟩

/-- The strata are not empty, pairwise disjoint, and cover the space. -/
theorem degenerateStratum_partition :
    (∀ i, (degenerateStratum i).Nonempty) ∧
      (Pairwise fun i j ↦ Disjoint (degenerateStratum i) (degenerateStratum j)) ∧
        ⋃ i, degenerateStratum i = Set.univ := by
  refine ⟨fun i ↦ ?_, fun i j ne ↦ Set.disjoint_left.mpr fun p hi hj ↦ ?_,
    Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.mpr ?_⟩
  · refine ⟨((![0, -1, 0, 1, 0] : Fin 5 → ℝ) i,
      (![![1, 0, 0], 0, ![0, 1, 0], 0, 0] : Fin 5 → Coord 3) i), ?_⟩
    fin_cases i <;> simp [degenerateStratum]
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
      Fin.reduceFinMk, ne_eq, not_true_eq_false] at ne hi hj <;> grind [mem_degenerateStratum p]
  · by_contra! h
    have := h 0
    have := h 1
    have := h 2
    have := h 3
    have := h 4
    grind [mem_degenerateStratum p]

/-- A point is in the closure of a set that contains a segment starting at the point, without the
point itself. -/
private theorem whitney_mem_closure {S : Set (ℝ × Coord 3)} {p : ℝ × Coord 3} (v : ℝ × Coord 3)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, p + t • v ∈ S) : p ∈ closure S :=
  mem_closure_of_tendsto (((by fun_prop : Continuous fun t : ℝ ↦ p + t • v).tendsto' 0 p
    (by simp)).mono_left nhdsWithin_le_nhds) h

/-- The closures of the strata. -/
theorem closure_degenerateStratum (i : Fin 5) : closure (degenerateStratum i) =
    (![Set.univ, {p | p.2 0 = 0 ∧ p.1 ≤ 0}, {p | p.2 0 = 0 ∧ p.1 = 0},
      {p | p.2 0 = 0 ∧ p.2 1 = 0 ∧ 0 ≤ p.1}, {p | p.2 0 = 0 ∧ p.2 1 = 0 ∧ p.1 = 0}] :
        Fin 5 → Set (ℝ × Coord 3)) i := by
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ne (x : ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), x + t ≠ 0 := by
    obtain rfl | hx := eq_or_ne x 0
    · exact pos.mono fun t ht ↦ by simpa using ht.ne'
    · exact nhdsWithin_le_nhds (((continuous_const.add continuous_id).tendsto' 0 x
        (by simp)).eventually_ne hx)
  have x : IsClosed {p : ℝ × Coord 3 | p.2 0 = 0} := isClosed_eq (by fun_prop) continuous_const
  have y : IsClosed {p : ℝ × Coord 3 | p.2 1 = 0} := isClosed_eq (by fun_prop) continuous_const
  have s : IsClosed {p : ℝ × Coord 3 | p.1 ≤ 0} := isClosed_le continuous_fst continuous_const
  have s' : IsClosed {p : ℝ × Coord 3 | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
  have z : IsClosed {p : ℝ × Coord 3 | p.1 = 0} := isClosed_eq continuous_fst continuous_const
  refine (closure_minimal (fun p hp ↦ ?_) ?_).antisymm fun p hp ↦
    whitney_mem_closure ((![0, -1, 0, 1, 0] : Fin 5 → ℝ) i,
      (![![1, 0, 0], 0, ![0, 1, 0], 0, 0] : Fin 5 → Coord 3) i) ?_
  · fin_cases i <;> simp [degenerateStratum] at hp ⊢ <;> grind
  · fin_cases i
    exacts [isClosed_univ, x.inter s, x.inter z, x.inter (y.inter s'), x.inter (y.inter z)]
  · filter_upwards [pos, ne (p.2 0), ne (p.2 1)] with t ht h₀ h₁
    fin_cases i <;> simp [degenerateStratum] at hp ⊢ <;> grind

/-- The condition of the frontier for the five strata. -/
theorem degenerateStratum_subset_closure (i j : Fin 5)
    (h : (degenerateStratum i ∩ closure (degenerateStratum j)).Nonempty) :
    degenerateStratum i ⊆ closure (degenerateStratum j) := by
  rw [closure_degenerateStratum] at h ⊢
  obtain ⟨q, hi, hj⟩ := h
  intro p hp
  fin_cases i <;> fin_cases j <;> simp [degenerateStratum] at hi hj hp ⊢ <;> grind

/-- **Whitney stratification of the zeros** (Proposition 9.6). Let the smooth function `a` vanish
exactly for `s ≤ 0`, and let `Z` be the set of the common zeros of the fields
`B(ξ, eᵢ) ∂ⱼ - B(ξ, eⱼ) ∂ᵢ` for the forms `B = x² + a(s) y²` on `ℝ³`.

* The five sets `degenerateStratum i` are a Whitney stratification of the whole space, with strata
  of the dimensions `4, 3, 2, 2, 1`.
* The first stratum is the complement of `Z`, and the other four are a Whitney stratification
  of `Z`. -/
theorem degenerateForm_isWhitneyStratification {a : smoothOn (⊤ : Opens ℝ)}
    (ha : ∀ s, a.1 s = 0 ↔ (s : ℝ) ≤ 0) :
    IsWhitneyStratification Set.univ degenerateStratum ![4, 3, 2, 2, 1]
        (fun i _ ↦ degenerateTangent i) ∧
      degenerateStratum 0 = {p | ∀ i j, quadraticField (degenerateForm a) i j p = 0}ᶜ ∧
        IsWhitneyStratification {p | ∀ i j, quadraticField (degenerateForm a) i j p = 0}
          (fun k : Fin 4 ↦ degenerateStratum k.succ) ![3, 2, 2, 1]
          fun k _ ↦ degenerateTangent k.succ := by
  obtain ⟨nonempty, disjoint, cover⟩ := degenerateStratum_partition
  have dim : (![4, 3, 2, 2, 1] : Fin 5 → ℕ) = fun i ↦ Module.finrank ℝ (degenerateTangent i) :=
    funext fun i ↦ (finrank_degenerateTangent i).symm
  have all : IsWhitneyStratification Set.univ degenerateStratum ![4, 3, 2, 2, 1]
      (fun i _ ↦ degenerateTangent i) := by
    rw [dim]
    exact isWhitneyStratification_of_subspaces degenerateTangent isClosed_univ cover nonempty
      disjoint degenerateStratum_eq_inter degenerateStratum_subset_closure
  have eq : degenerateStratum 0 =
      {p | ∀ i j, quadraticField (degenerateForm a) i j p = 0}ᶜ := Set.ext fun p ↦
    (mem_degenerateStratum p).1.trans (Iff.trans (by rw [not_and_or, not_or, not_le])
      (not_congr (degenerateForm_zeros ha p)).symm)
  refine ⟨all, eq, all.comp (Fin.succ_injective 4) (isOpen_compl_iff.mp (eq ▸ whitney_isOpen)) ?_⟩
  refine Set.ext fun p ↦ Iff.trans ?_ ((not_congr (Set.ext_iff.mp eq p)).trans not_not)
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩ h0
    exact Set.disjoint_left.mp (disjoint (Fin.succ_ne_zero k)) hk h0
  · intro h0
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (cover ▸ Set.mem_univ p)
    induction i using Fin.cases with
    | zero => exact absurd hi h0
    | succ k => exact ⟨k, hi⟩

end Resolution
