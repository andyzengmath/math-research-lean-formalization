module

public import Submersion.Factorization.GramJets.Quadratic
public import Submersion.Interval.Rational.Projection

/-!
# An even-dimensional row space for the Gram induction

The row space has exactly twice the row dimension. Each induction
step adds one scalar coordinate and one spare real coordinate.
-/

@[expose] public section

noncomputable section

namespace Submersion.Factorization.GramJets

open Module Submersion.Interval.Local.Rational

open scoped InnerProductSpace

abbrev Width (p : ℕ) := Twin (Euclid p)
abbrev Enlarged (p : ℕ) := WithLp 2 (Twin ℝ × Width p)

theorem width_dim (p : ℕ) : finrank ℝ (Width p) = 2*p := by
  rw [twin_dim]
  simp [Euclid, two_mul]

theorem enlarged_dim (p : ℕ) : finrank ℝ (Enlarged p) = finrank ℝ (Width (p+1)) := by
  rw [(WithLp.linearEquiv 2 ℝ (Twin ℝ × Width p)).finrank_eq, finrank_prod,
    twin_dim (E := ℝ), width_dim, width_dim, finrank_self]
  omega

def extendIso (p : ℕ) : Enlarged p ≃ₗᵢ[ℝ] Width (p+1) :=
  (stdOrthonormalBasis ℝ (Enlarged p)).equiv (stdOrthonormalBasis ℝ (Width (p+1)))
    (finCongr (enlarged_dim p))

def realColumns (p : ℕ) : Width p ≃ₗᵢ[ℝ] Euclid (2*p) :=
  ((stdOrthonormalBasis ℝ (Width p)).reindex (finCongr (width_dim p))).repr

variable {p : ℕ}

def extend (x : ℝ) (v : Width p) : Width (p+1) :=
  extendIso p (WithLp.toLp 2 (pair x 0, v))

theorem extend_inner (x y : ℝ) (v w : Width p) :
    ⟪extend x v, extend y w⟫_ℝ = x*y + ⟪v, w⟫_ℝ := by
  rw [extend, extend, LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
  change ⟪pair x 0, pair y 0⟫_ℝ + ⟪v, w⟫_ℝ = _
  simp [pair, WithLp.prod_inner_apply, mul_comm]

theorem extend_poly {f : ℝ → ℝ} {v : ℝ → Width p} (h : Scalar f) (b : VectorPoly v) :
    VectorPoly (fun t ↦ extend (f t) (v t)) := by
  let S := (WithLp.linearEquiv 2 ℝ (Twin ℝ × Width p)).symm.toLinearMap
  let C := S.comp (LinearMap.inr ℝ (Twin ℝ) (Width p))
  let u := S (pair 1 0, 0)
  have eq (t) : f t • u + C (v t) = WithLp.toLp 2 (pair (f t) 0, v t) := by
    change f t • S _ + S (0, v t) = S (pair (f t) 0, v t)
    rw [← map_smul, ← map_add]
    congr 1
    simp [pair, ← WithLp.toLp_smul, Prod.smul_mk]
  have d := (h.vector u).add (b.map C)
  simp_rw [eq] at d
  exact d.map (extendIso p).toLinearEquiv.toLinearMap

theorem add_row {S : ℝ → Fin p → Fin p → ℝ} {M : ℝ → Fin (p+1) → Fin (p+1) → ℝ}
    (h : HasGram (Width p) S) (x : Fin (p+1) → ℝ → ℝ) (hx : ∀ i, Scalar (x i))
    (l : ∀ t j, M t 0 j = x 0 t * x j t)
    (r : ∀ t i, M t i 0 = x i t * x 0 t)
    (s : ∀ t i j, M t i.succ j.succ = x i.succ t * x j.succ t + S t i j) :
    HasGram (Width (p+1)) M := by
  obtain ⟨F, hf, eq⟩ := h
  let V : Fin (p+1) → ℝ → Width p := Fin.cons (fun _ ↦ 0) F
  have v (i) : VectorPoly (V i) := by
    cases i using Fin.cases with
    | zero => simpa [V] using (VectorPoly.const (0 : Width p))
    | succ i => simpa [V] using hf i
  refine ⟨_, fun i ↦ extend_poly (hx i) (v i), fun t i j ↦ ?_⟩
  rw [extend_inner]
  cases i using Fin.cases with
  | zero => simp [V, l]
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [V, r]
    | succ j => simp [V, s, eq]

end Submersion.Factorization.GramJets
