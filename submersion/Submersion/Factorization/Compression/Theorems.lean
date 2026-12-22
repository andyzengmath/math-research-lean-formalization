module

public import Submersion.Factorization.Compression.Endpoint
public import Submersion.Factorization.Compression.Input
public import Submersion.Factorization.Positive.Columns
public import Submersion.Factorization.Positive.Splitting

/-!
# Two-column compression and existence in Frobenius norm

A replacement is made on both entire punctured sides. Its first
two norm comparisons are equalities and its acceleration norm
can only decrease. Any C² extension of the input suffices.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Compression

open Submersion.Interval Interval.Local.Rational GramJets Asymptotics

variable {p k : ℕ} {I : Set ℝ} {G : ℝ → Op p} {C : ℝ → Mat p k} {D : ℝ → Mat p 2}

/-- The identity on ordinary rectangular real matrices. -/
def Factor (I : Set ℝ) (G : ℝ → Op p) (C : ℝ → Mat p k) :=
  ∀ t ∈ I, Matrix.of (C t) * (Matrix.of (C t)).transpose = Matrix.of (entries (G t))

theorem factor_iff :
    Factor I G C ↔ ∀ t ∈ I, GramJets.gram (C t) = entries (G t) := by
  constructor
  · intro h t ht
    funext i j
    exact congrArg (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M i j) (h t ht)
  intro h t ht
  rw [← h t ht]
  rfl

theorem Replacement.decay (d : Replacement I G C D) (j : ℕ) (hj : j ≤ 2)
    (l : Filter ℝ) (inside : I \ {0} ∈ l) (b : ℝ → ℝ)
    (le : (fun t ↦ frobenius (iteratedDeriv j C t)) =O[l] b) :
    (fun t ↦ frobenius (iteratedDeriv j D t)) =O[l] b := by
  apply IsBigO.trans _ le
  apply IsBigO.of_bound 1
  filter_upwards [inside] with t ht
  rw [one_mul, Real.norm_of_nonneg (show 0 ≤ frobenius (iteratedDeriv j D t)
    from Real.sqrt_nonneg _)]
  exact ((d.compare t ht).jet j hj).trans (le_abs_self _)

/-- Compression of any finite-column input, with endpoint preservation
and the same replacement for all the estimates. -/
theorem two_column_compression (g : Data I G) (s : ContDiffOn ℝ 2 C (I \ {0}))
    (eq : Factor (I \ {0}) G C) :
    ∃ D : ℝ → Mat p 2, Factor I G D ∧ Replacement I G C D ∧
      (∀ E, ContDiffOn ℝ 2 E I → EqOn E C (I \ {0}) → ContDiffOn ℝ 2 D I) ∧
      ∀ j ≤ 2, ∀ N : ℕ, ((fun t ↦ frobenius (iteratedDeriv j C t)) =O[𝓝[≠] (0:ℝ)]
        (fun t ↦ |t|^N)) →
        (fun t ↦ frobenius (iteratedDeriv j D t)) =O[𝓝[≠] (0:ℝ)] (fun t ↦ |t|^N) := by
  obtain ⟨D,d⟩ := replacement g.curve s (factor_iff.mp eq)
  refine ⟨D, factor_iff.mpr d.factor, d, ?_, ?_⟩
  · intro E se e
    apply (d.other g.op e).extend g.curve _ se
    intro t ht
    rw [e ht]
    exact factor_iff.mp eq t ht
  intro j hj N
  apply d.decay j hj
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (g.op.mem_nhds g.mem)) self_mem_nhdsWithin

def pack (p : ℕ) : WithLp 2 (Space p × Space p) →L[ℝ] Mat p 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i ↦ ![v.fst i, v.snd i]
      map_add' := by
        intro a b
        funext i j
        fin_cases j <;> rfl
      map_smul' := by
        intro c a
        funext i j
        fin_cases j <;> rfl }

theorem pack_gram {a b : ℝ → Space p} (h : Gram I G a b) :
    Factor I G (fun t ↦ pack p (WithLp.toLp 2 (a t, b t))) := by
  apply factor_iff.mpr
  intro t ht
  funext i j
  change (∑ l : Fin 2, ![a t i,b t i] l * ![a t j,b t j] l) =
    (G t (EuclideanSpace.basisFun (Fin p) ℝ j)) i
  rw [Fin.sum_univ_two, h t ht, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, starRingEnd_apply, star_trivial,
    one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Existence with smooth punctured columns and all three rapid
Frobenius estimates in the original matrix coordinates. -/
theorem two_column_existence (g : Data I G) :
    ∃ D : ℝ → Mat p 2, Factor I G D ∧ ContDiffOn ℝ 2 D I ∧ ContDiffOn ℝ ∞ D (I \ {0}) ∧
      ∀ j ≤ 2, ∀ N : ℕ,
        (fun t ↦ frobenius (iteratedDeriv j D t)) =O[𝓝 (0:ℝ)] (fun t ↦ |t|^N) := by
  obtain ⟨a,b,u,v,e⟩ := Positive.positive_splitting _ _ g.curve
  let D (t) := pack p (WithLp.toLp 2 (a t, b t))
  have d : SecondJet I D :=
    (Positive.pair_jet g.op g.mem u v).map (pack p) g.op g.mem
  refine ⟨D, pack_gram e, d.regular, d.smooth, fun j hj N ↦ ?_⟩
  have fast : Rapid (iteratedDeriv j D) := by
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simpa using d.value
    · simpa using d.velocity
    simpa [iteratedDeriv_succ] using d.acceleration
  apply (rapid_iff.mp (rapid_frobenius fast) N).trans
  exact isBigO_of_le _ (fun _ ↦ by simp [norm_pow, Real.norm_eq_abs])

end Submersion.Factorization.Compression
