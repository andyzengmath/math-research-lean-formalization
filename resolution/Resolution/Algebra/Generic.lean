module

public import Resolution.Algebra.Minors
public import Resolution.Algebra.Syzygy
public import Resolution.Germs
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Pointwise exactness on the tube

A fibrewise exact complex of polynomial matrices is exact after evaluation at a dense set of
points of the tube. Away from the zero section, the differentials beyond the first `c - 1` have
constant rank.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {a b c e : ℕ}

/-- A nonzero real polynomial is nonzero on a dense set. -/
theorem dense_eval_ne_zero {P : MvPolynomial (Fin c) ℝ} (h : P ≠ 0) :
    Dense {y : Coord c | eval y P ≠ 0} := by
  refine dense_iff_inter_open.mpr fun U op ⟨x, hx⟩ ↦ ?_
  obtain ⟨u, hu, sub⟩ := isOpen_pi_iff'.mp op x hx
  by_contra empty
  refine h (funext_set u (fun i ↦ ?_) fun y hy ↦ ?_)
  · exact infinite_of_mem_nhds (x i) ((hu i).1.mem_nhds (hu i).2)
  · by_contra ne
    exact empty ⟨y, sub hy, by simpa using ne⟩

/-- An exact pair of polynomial matrices is exact at every point where one polynomial is
nonzero. -/
theorem exists_exact_eval {M : Matrix (Fin a) (Fin b) (MvPolynomial (Fin c) ℝ)}
    {N : Matrix (Fin b) (Fin e) (MvPolynomial (Fin c) ℝ)} (h : Function.Exact N.mulVec M.mulVec) :
    ∃ P : MvPolynomial (Fin c) ℝ, P ≠ 0 ∧ ∀ y, eval y P ≠ 0 →
      ∀ v, M.map (eval y) *ᵥ v = 0 → ∃ u, N.map (eval y) *ᵥ u = v := by
  -- The polynomial is a nonzero minor `δ` of maximal order; it has a matrix `G` with `M G M = δ M`.
  obtain ⟨I, J, ne⟩ := exists_minor_ne_zero (D := M) le_rfl
  have split : M * minorInverse M I J * M = minor M I J • M :=
    mul_minorInverse_mul M I J (minor_eq_zero_of_rank_lt (Nat.lt_succ_self _))
  refine ⟨minor M I J, ne, fun y hy v hv ↦ ?_⟩
  -- For the constant vector `z = v`, the vector `δ z - G M z` is annihilated by `M`. Its value at
  -- `y` is `δ(y) v`.
  let z : Fin b → MvPolynomial (Fin c) ℝ := fun i ↦ C (v i)
  have value_z : eval y ∘ z = v := funext fun i ↦ eval_C _
  have value_Mz : eval y ∘ (M *ᵥ z) = 0 := funext fun i ↦ by
    rw [Function.comp_apply, RingHom.map_mulVec, value_z, hv]
  obtain ⟨u, hu⟩ := (h (minor M I J • z - minorInverse M I J *ᵥ (M *ᵥ z))).mp <| by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      split, Matrix.smul_mulVec, sub_self]
  have value_u : N.map (eval y) *ᵥ (eval y ∘ u) = eval y (minor M I J) • v := funext fun i ↦ by
    rw [← RingHom.map_mulVec, hu, Pi.sub_apply, map_sub, RingHom.map_mulVec, value_Mz]
    simp [z]
  exact ⟨(eval y (minor M I J))⁻¹ • (eval y ∘ u), by
    rw [Matrix.mulVec_smul, value_u, inv_smul_smul₀ hy]⟩

theorem genericExact_valueMatrix {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)}
    (h : ∀ s : V, Function.Exact (N.map (fibre s)).mulVec (M.map (fibre s)).mulVec) (s : V)
    (y : Coord c) : GenericExact (valueMatrix M) (valueMatrix N) ((s : E), y) := by
  filter_upwards [(isOpen_tube V c).mem_nhds s.2] with ⟨t, z⟩ ht
  obtain ⟨P, ne, hP⟩ := exists_exact_eval (h ⟨t, ht⟩)
  have near : Tendsto (fun x ↦ (t, x)) (𝓝 z) (𝓝 (t, z)) :=
    (Continuous.prodMk_right t).tendsto z
  refine near.frequently ((mem_closure_iff_frequently.mp (dense_eval_ne_zero ne z)).mono ?_)
  intro x hx
  rw [valueMatrix_of_mem M (x := (t, x)) ht, valueMatrix_of_mem N (x := (t, x)) ht]
  exact hP x hx

/-- If `ρ` vanishes beyond some index, then the sums `f j + f (j + 1) = ρ (j + 1)` with `i ≤ j`
determine the value `f i` of a sequence `f`. -/
theorem exists_eq_of_add_succ_eq {ρ : ℕ → ℕ} {l : ℕ} (zero : ∀ j, l < j → ρ j = 0)
    (i : ℕ) : ∃ r, ∀ f : ℕ → ℕ, (∀ j, i ≤ j → f j + f (j + 1) = ρ (j + 1)) → f i = r := by
  obtain ⟨n, hn⟩ : ∃ n, l ≤ i + n := ⟨l, Nat.le_add_left l i⟩
  induction n generalizing i with
  | zero =>
    refine ⟨0, fun f hf ↦ ?_⟩
    have := hf i le_rfl
    have := zero (i + 1) (by lia)
    lia
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih (i + 1) (by lia)
    refine ⟨ρ (i + 1) - r, fun f hf ↦ ?_⟩
    have := hf i le_rfl
    have := hr f fun j hj ↦ hf j (by lia)
    lia

/-- The generic rank of each differential does not depend on the parameter. -/
theorem GradedComplex.rank_fibre_eq (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s) (i : ℕ)
    (s s' : V) : ((K.d i).map (fibre s)).rank = ((K.d i).map (fibre s')).rank := by
  obtain ⟨r, hr⟩ := exists_eq_of_add_succ_eq K.rank_eq_zero i
  have rank_eq (t : V) : ((K.d i).map (fibre t)).rank = r :=
    hr (fun j ↦ ((K.d j).map (fibre t)).rank) fun j _ ↦
      (rank_add_rank_of_exact (ex t j)).trans (Fintype.card_fin _)
  rw [rank_eq, rank_eq]

/-- The fibres of a homogeneous matrix are homogeneous. -/
private theorem homogeneous_map_fibre {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ}
    {A : Matrix (Fin a) (Fin b) (Poly V c)} (h : Homogeneous w₀ w₁ A) (s : V) :
    Homogeneous w₀ w₁ (A.map (fibre s)) :=
  fun i j k ne ↦ h i j k fun zero ↦ ne (by simp [zero])

/-- In an exact fibre, the differential with index `j` is followed by `j` exact steps. -/
private theorem GradedComplex.syz_fibre (K : GradedComplex V c) {s : V} (ex : K.FibreExact s) :
    ∀ {k j : ℕ}, k ≤ j → Syz k ((K.d j).map (fibre s))
  | 0, _, _ => trivial
  | _ + 1, j + 1, h => ⟨_, _, ex j, K.syz_fibre ex (Nat.le_of_succ_le_succ h)⟩

/-- Away from the zero section, the differentials from the `c`-th on have constant rank. -/
theorem GradedComplex.exists_rank_eq (K : GradedComplex V c) (ex : ∀ s, K.FibreExact s) {i : ℕ}
    (hi : c ≤ i + 1) :
    ∃ r : ℕ, ∀ (s : V) (y : Coord c), y ≠ 0 → (valueMatrix (K.d i) ((s : E), y)).rank = r := by
  obtain ⟨r, hr⟩ := exists_eq_of_add_succ_eq K.rank_eq_zero i
  refine ⟨r, fun s y hy ↦ hr (fun j ↦ (valueMatrix (K.d j) ((s : E), y)).rank) fun j hj ↦ ?_⟩
  have pair := exact_eval (homogeneous_map_fibre (K.homogeneous j) s)
    (homogeneous_map_fibre (K.homogeneous (j + 1)) s) (ex s j) (K.syz_fibre (ex s) (by lia)) hy
  simp only [valueMatrix_of_mem _ (x := ((s : E), y)) s.2]
  exact (rank_add_rank_of_exact pair).trans (Fintype.card_fin _)

end Resolution
