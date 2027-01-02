module

public import KernelKZero.RelativeClasses
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Families of homomorphisms which induce the same map on `K_{ℂ,0}`

Let `Φ t : D → E` be homomorphisms of complex algebras without unit, where `t` is a point of a
connected space. Suppose that for matrices `T` over `D`, `V` over `E` and `c` over `ℂ`, and for
every point `s`, the matrix `(Φ t T - Φ s T) (c + V)` is quasi-regular if `t` is close to `s`. Then
all `Φ t` induce the same map on the groups `K_{ℂ,0}` (`scalarRelMap_eq_of_isQuasiregular`).

Indeed, let `P` be an idempotent matrix over `ℂ ⊕ D`, and let `P t` be its image under `Φ t`. Then
`P t * P s + (1 - P t) * (1 - P s) = 1 + (P t - P s) * (2 * P s - 1)`, and this matrix is invertible
if `t` is close to `s`. So it conjugates `P s` to `P t`, and the class of `P t` is locally constant.
-/

@[expose] public section

open BanachK EndpointMatrices KernelJets Topology

namespace KernelKZero

variable {D E : Type*} [NonUnitalRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D]
  [NonUnitalRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E]

/-- The product `X (c + V)` of a matrix `X` over `E` and the matrix `c + V` over `ℂ ⊕ E`. -/
def mulScalarAdd {n : ℕ} (X V : Matrix (Fin n) (Fin n) E) (c : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) E :=
  X * V + Matrix.of fun k j ↦ ∑ l, c l j • X k l

theorem inrMatrix_mulScalarAdd {n : ℕ} (X V : Matrix (Fin n) (Fin n) E)
    (c : Matrix (Fin n) (Fin n) ℂ) :
    inrMatrix (mulScalarAdd X V c) = inrMatrix X * (scalarMatrix c + inrMatrix V) := by
  refine Matrix.ext fun k j ↦ ?_
  let ι : E →+ Unitization ℂ E := (Unitization.inrNonUnitalAlgHom ℂ E : E →+ Unitization ℂ E)
  have h₁ : inrMatrix (mulScalarAdd X V c) k j =
      ι ((∑ l, X k l * V l j) + ∑ l, c l j • X k l) := by
    change ((mulScalarAdd X V c k j : E) : Unitization ℂ E) = _
    rw [mulScalarAdd, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
    rfl
  rw [h₁, map_add, map_sum, map_sum, ← Finset.sum_add_distrib, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change ((X k l * V l j : E) : Unitization ℂ E) + ((c l j • X k l : E) : Unitization ℂ E) =
    (X k l : Unitization ℂ E) * (Unitization.inl (c l j) + (V l j : Unitization ℂ E))
  rw [mul_add, Unitization.inr_mul_inl, Unitization.inr_mul, add_comm]

/-- Let `Φ t : D → E` be homomorphisms of complex algebras, where `t` is a point of a connected
space. Suppose that for all square matrices `T` over `D`, `V` over `E` and `c` over `ℂ` of the same
size and for every point `s`, the matrix `(Φ t T - Φ s T) (c + V)` is quasi-regular if `t` is close
to `s`. Then all `Φ t` induce the same map `K_{ℂ,0}(D) → K_{ℂ,0}(E)`. -/
theorem scalarRelMap_eq_of_isQuasiregular {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Φ : X → D →ₙₐ[ℂ] E}
    (h : ∀ (n : ℕ) (T : Matrix (Fin n) (Fin n) D) (V : Matrix (Fin n) (Fin n) E)
      (c : Matrix (Fin n) (Fin n) ℂ) (s : X), ∀ᶠ t in 𝓝 s,
        IsQuasiregular (mulScalarAdd (T.map (Φ t) - T.map (Φ s)) V c)) (s t : X) :
    scalarRelMap (Φ s) = scalarRelMap (Φ t) := by
  refine AddMonoidHom.ext fun x ↦ Subtype.ext ?_
  obtain ⟨n, P, hP, k, hx⟩ := KZero.exists_eq_cls_sub x.1
  have hloc : IsLocallyConstant fun t ↦ KZero.map (unitizationMap (Φ t)) x.1 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s ↦ ?_
    let T : Matrix (Fin n) (Fin n) D := P.map fun x ↦ x.snd
    let c : Matrix (Fin n) (Fin n) ℂ := P.map fun x ↦ x.fst
    filter_upwards [h n T (T.map (Φ s) + T.map (Φ s)) (2 * c - 1) s] with t ht
    have hPs := isIdempotentElem_map (unitizationMap (Φ s)) hP
    have hPt := isIdempotentElem_map (unitizationMap (Φ t)) hP
    rw [hx, map_sub, map_sub, KZero.map_cls, KZero.map_cls, KZero.map_free, KZero.map_free]
    refine congrArg (· - KZero.free _ k) (KZero.cls_eq_of_equiv _ _ (.of_isConj hPt
      (isConj_of_isUnit hPt hPs ?_)))
    have hmap (r : X) : P.map (unitizationMap (Φ r)) =
        scalarMatrix c + inrMatrix (T.map (Φ r)) := Matrix.ext fun _ _ ↦ rfl
    have h₁ : P.map (unitizationMap (Φ t)) - P.map (unitizationMap (Φ s)) =
        inrMatrix (T.map (Φ t) - T.map (Φ s)) := by
      have h₂ : inrMatrix (T.map (Φ t) - T.map (Φ s)) =
          inrMatrix (T.map (Φ t)) - inrMatrix (T.map (Φ s)) :=
        Matrix.ext fun _ _ ↦ Unitization.inr_sub ..
      rw [hmap, hmap, h₂, add_sub_add_left_eq_sub]
    have h₃ : 2 * P.map (unitizationMap (Φ s)) - 1 =
        scalarMatrix (2 * c - 1) + inrMatrix (T.map (Φ s) + T.map (Φ s)) := by
      have h₄ : inrMatrix (T.map (Φ s) + T.map (Φ s)) =
          inrMatrix (T.map (Φ s)) + inrMatrix (T.map (Φ s)) :=
        Matrix.ext fun _ _ ↦ Unitization.inr_add ..
      have h₅ : scalarMatrix (D := E) (2 * c - 1) = 2 * scalarMatrix c - 1 := by
        change (algebraMap ℂ (Unitization ℂ E)).mapMatrix (2 * c - 1) =
          2 * (algebraMap ℂ (Unitization ℂ E)).mapMatrix c - 1
        rw [map_sub, map_mul, map_ofNat, map_one]
      rw [hmap, h₄, h₅, mul_add, two_mul (inrMatrix _)]
      abel
    have h₂ : P.map (unitizationMap (Φ t)) * P.map (unitizationMap (Φ s)) +
        (1 - P.map (unitizationMap (Φ t))) * (1 - P.map (unitizationMap (Φ s))) =
        1 + (P.map (unitizationMap (Φ t)) - P.map (unitizationMap (Φ s))) *
          (2 * P.map (unitizationMap (Φ s)) - 1) := by
      have h₆ : (P.map (unitizationMap (Φ t)) - P.map (unitizationMap (Φ s))) *
          (2 * P.map (unitizationMap (Φ s)) - 1) =
          2 * (P.map (unitizationMap (Φ t)) * P.map (unitizationMap (Φ s))) -
            P.map (unitizationMap (Φ t)) -
            2 * (P.map (unitizationMap (Φ s)) * P.map (unitizationMap (Φ s))) +
            P.map (unitizationMap (Φ s)) := by noncomm_ring
      rw [h₆, hPs.eq]
      noncomm_ring
    rw [h₂, h₁, h₃, ← inrMatrix_mulScalarAdd]
    exact isUnit_one_add_inrMatrix ht
  exact hloc.apply_eq_of_preconnectedSpace s t

end KernelKZero
