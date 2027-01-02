module

public import Resolution.Analysis.Local
public import Resolution.Higher.Complex
public import Resolution.Perfection.Basic
import Resolution.Algebra.Generic
import Resolution.Flatness.Main

/-!
# The values of smooth cycles at a point

Let `F₀ ← F₁ ← ⋯ ← F_r` be a finite complex of matrices of polynomials in the normal variables whose
coefficients are smooth functions of a parameter `s ∈ V`. No weights are required. The matrix `dᵢ`
is the one of the map `Fᵢ₊₁ → Fᵢ`, which the paper calls `d_{i+1}`. Suppose that for every `s` the
complex of real polynomial matrices over `s` is exact at the terms after `F₀`
(`FreeComplex.FibreExact`).

* `FreeComplex.FibreExact.germEval_mem_range`: if `z` is a smooth cycle of `Fᵢ₊₁` near a point
  `(s, y)`, then its value at this point is in the image of the real matrix `dᵢ₊₁(s, y)`. It is not
  claimed that `z` is a smooth boundary. The statement for two consecutive matrices is
  `germEval_mem_range_of_exact_fibre`; it requires exactness only over the one parameter `s`.
* `FreeComplex.eq_zero_of_last_mulVec_eq_zero`: the last matrix is injective on the smooth sections
  over every open subset of the tube.

For the first statement the parameter is fixed. The cycle is then a cycle of smooth functions of
`y`, and smooth functions are flat over the real polynomials, so it is a smooth combination of the
polynomial cycles over `s`. For the second statement, a maximal minor of the last matrix over `s` is
a nonzero polynomial, and it is nonzero on a dense set.
-/

@[expose] public section

noncomputable section

open Filter Topology MvPolynomial TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {a b c e : ℕ}

/-- Let `N` and `M` be two polynomial matrices that form an exact pair over the parameter `s`. If a
vector of smooth germs at `(s, y)` is annihilated by `M`, then its value at `(s, y)` is in the image
of the real matrix `N(s, y)`. -/
theorem germEval_mem_range_of_exact_fibre {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} {s : V}
    (ex : Function.Exact (N.map (fibre s)).mulVec (M.map (fibre s)).mulVec) {y : Coord c}
    {z : Fin b → SmoothGerm ((s : E), y)} (cycle : M.map (toGerm s y) *ᵥ z = 0) :
    (fun j ↦ germEval ((s : E), y) (z j)) ∈ Set.range (valueMatrix N ((s : E), y)).mulVec := by
  obtain ⟨f, hf, rfl⟩ := exists_representative z
  have near := (toGerm_mulVec M s y (SmoothNear.pi_iff.mp hf) (g := fun _ _ ↦ 0)
    fun _ ↦ .const 0).mp cycle
  -- the parameter is fixed, and the parameter space becomes a point
  let ι (x : Coord 0 × Coord c) : E × Coord c := ((s : E), x.2)
  have sι : ContDiff ℝ ∞ ι := contDiff_const.prodMk contDiff_snd
  have near' : ∀ᶠ x in 𝓝 ((0 : Coord 0), y), (M.map (fibre s)).map (eval x.2) *ᵥ f (ι x) = 0 := by
    filter_upwards [sι.continuous.continuousAt.eventually near] with x hx
    rwa [valueMatrix_of_mem M (x := ι x) s.2] at hx
  obtain ⟨w, -, hw⟩ := exactNear_of_exact ex ((0 : Coord 0), y) (fun x ↦ f (ι x))
    (hf.comp (q := ι) (.of_contDiff sι)) near'
  refine ⟨w (0, y), ?_⟩
  rw [valueMatrix_of_mem N (x := ((s : E), y)) s.2]
  exact hw.self_of_nhds

/-- A polynomial matrix that is injective over every parameter has no kernel in the continuous
vector functions on an open subset of the tube. -/
theorem eq_zero_of_injective_fibre {M : Matrix (Fin a) (Fin b) (Poly V c)}
    (inj : ∀ s : V, Function.Injective (M.map (fibre s)).mulVec) {U : Set (E × Coord c)}
    (op : IsOpen U) (hU : ∀ x ∈ U, x.1 ∈ V) {u : E × Coord c → Fin b → ℝ} (hu : ContinuousOn u U)
    (zero : ∀ x ∈ U, valueMatrix M x *ᵥ u x = 0) : ∀ x ∈ U, u x = 0 := by
  rintro ⟨s, y⟩ hx
  have hs : s ∈ V := hU _ hx
  obtain ⟨P, ne, hP⟩ := exists_exact_eval (exact_of_injective (inj ⟨s, hs⟩) 0)
  let W : Set (Coord c) := (fun y' ↦ (s, y')) ⁻¹' U
  have opW : IsOpen W := op.preimage (Continuous.prodMk_right s)
  have cont : ContinuousOn (fun y' ↦ u (s, y')) W :=
    hu.comp (Continuous.prodMk_right s).continuousOn fun _ h ↦ h
  have vanish (y' : Coord c) (h : y' ∈ W ∩ {y | eval y P ≠ 0}) : u (s, y') = 0 := by
    have eq := zero (s, y') h.1
    rw [valueMatrix_of_mem M (x := (s, y')) hs] at eq
    obtain ⟨v, hv⟩ := hP y' h.2 _ eq
    rw [← hv, Subsingleton.elim v 0, Matrix.mulVec_zero]
  have mem : y ∈ closure (W ∩ {y | eval y P ≠ 0}) :=
    (dense_eval_ne_zero ne).open_subset_closure_inter opW hx
  exact tendsto_nhds_unique_of_frequently_eq (cont.continuousAt (opW.mem_nhds hx))
    tendsto_const_nhds ((mem_closure_iff_frequently.mp mem).mono vanish)

/-- A polynomial matrix that is injective over every parameter is injective on the smooth vector
functions on every open subset of the tube. -/
theorem injective_toSmooth_of_injective_fibre {M : Matrix (Fin a) (Fin b) (Poly V c)}
    (inj : ∀ s : V, Function.Injective (M.map (fibre s)).mulVec) {U : Opens (E × Coord c)}
    (hU : ∀ x ∈ U, x.1 ∈ V) : Function.Injective (M.map (toSmooth hU)).mulVec := by
  refine (injective_iff_map_eq_zero (M.map (toSmooth hU)).mulVecLin).mpr fun u hu ↦ ?_
  have zero (x : E × Coord c) (hx : x ∈ U) :
      valueMatrix M x *ᵥ (fun j ↦ extend (u j).1 x) = 0 := funext fun i ↦ by
    refine Eq.trans ?_ (congrArg (fun f ↦ f.1 ⟨x, hx⟩) (congrFun hu i))
    refine Eq.trans ?_ (RingHom.map_mulVec (evalAt (⟨x, hx⟩ : U) : smoothOn U →+* ℝ) _ u i).symm
    exact Fintype.sum_congr _ _ fun j ↦
      congrArg (value (M i j) x * ·) (extend_of_mem (u j).1 hx)
  have all := eq_zero_of_injective_fibre inj U.isOpen hU
    (continuousOn_pi.mpr fun j ↦ (contDiffOn_extend (u j)).continuousOn) zero
  exact funext fun j ↦ Subtype.ext <| funext fun x ↦
    (extend_coe (u j).1 x).symm.trans (congrFun (all x x.2) j)

namespace FreeComplex

/-- The complex of real polynomial matrices over the parameter `s` is exact at every term after
`F₀`. Since the terms vanish beyond the length, the last matrix is injective over `s`. -/
def FibreExact (F : FreeComplex (Poly V c)) (s : V) : Prop :=
  ∀ i, Function.Exact ((F.d (i + 1)).map (fibre s)).mulVec ((F.d i).map (fibre s)).mulVec

variable {F : FreeComplex (Poly V c)}

/-- **Lemma 6.1 of the paper, values of smooth cycles.** Let `F₀ ← F₁ ← ⋯` be a finite complex of
free modules over the polynomials with smooth coefficients that is exact at the terms after `F₀`
over the parameter `s`. If `z` is a germ at `(s, y)` of a smooth section of `Fᵢ₊₁` with `dᵢ z = 0`,
then the value of `z` at `(s, y)` is in the image of the real matrix `dᵢ₊₁(s, y)`. -/
theorem FibreExact.germEval_mem_range {s : V} (ex : F.FibreExact s) (i : ℕ) (y : Coord c)
    (z : Fin (F.rank (i + 1)) → SmoothGerm ((s : E), y))
    (cycle : (F.d i).map (toGerm s y) *ᵥ z = 0) :
    (fun j ↦ germEval ((s : E), y) (z j)) ∈
      Set.range (valueMatrix (F.d (i + 1)) ((s : E), y)).mulVec :=
  germEval_mem_range_of_exact_fibre (ex i) cycle

/-- **Lemma 6.1 of the paper, injectivity of the last matrix.** Let `F₀ ← F₁ ← ⋯` be a finite
complex of free modules over the polynomials with smooth coefficients that is exact at the terms
after `F₀` over every parameter, and let `Fᵢ₊₁` be its last term. If `u` is a smooth section of
`Fᵢ₊₁` on an open subset of the tube with `dᵢ u = 0`, then `u = 0`. -/
theorem eq_zero_of_last_mulVec_eq_zero (ex : ∀ s : V, F.FibreExact s) {i : ℕ}
    (last : F.length = i + 1) {U : Opens (E × Coord c)} (hU : ∀ x ∈ U, x.1 ∈ V)
    (u : Fin (F.rank (i + 1)) → smoothOn U) (zero : (F.d i).map (toSmooth hU) *ᵥ u = 0) :
    u = 0 := by
  have inj (s : V) : Function.Injective ((F.d i).map (fibre s)).mulVec := by
    have empty : IsEmpty (Fin (F.rank (i + 1 + 1))) := by
      rw [F.rank_eq_zero (i + 1 + 1) (by omega)]
      infer_instance
    refine (injective_iff_map_eq_zero ((F.d i).map (fibre s)).mulVecLin).mpr fun v hv ↦ ?_
    obtain ⟨w, hw⟩ := (ex s i v).mp hv
    rw [← hw, Subsingleton.elim w 0, Matrix.mulVec_zero]
  exact injective_toSmooth_of_injective_fibre inj hU (zero.trans (Matrix.mulVec_zero _).symm)

end FreeComplex

end Resolution
