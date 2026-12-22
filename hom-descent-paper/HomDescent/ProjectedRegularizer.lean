module

public import HomDescent.Coefficient
public import HomDescent.Double
public import Mathlib.Topology.DenseEmbedding

/-!
# The coefficient parametrix on shifted Banach levels

Density in each grade gives the degrees of the extended operators. Density
in the full algebra gives their identities and transition squares. The
regularizing remainder takes values one level higher, so the parametrix
identity projects its value down one level.
-/

@[expose] public section

noncomputable section
namespace HomDescent.Tower.Coordinates

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A] {T : Tower}

/-- The homogeneous coefficient projections for the generator coordinates. -/
structure FormReadings (D : Curved.Coefficients A) (G : T.Coordinates) (N : ℕ) where
  read : ∀ n, A →ₗ[ℂ] G.A n
  dense : ∀ n, DenseRange (read n)
  compat : ∀ n a, G.p n (read (n + 1) a) = read n a
  grade : ∀ n i a, a ∈ D.grade i → read n a ∈ G.formDegree n i
  closed : ∀ n i, IsClosed (G.formDegree n i : Set (G.A n))
  grade_dense : ∀ n i, (G.formDegree n i : Set (G.A n)) ⊆ closure (read n '' (D.grade i : Set A))
  spans : ∀ n, (⨆ i : Fin (N + 1), G.formDegree n i.val) = ⊤
  negative : ∀ n, G.formDegree n (-1) = ⊥

namespace FormReadings

variable {D : Curved.Coefficients A} {G : T.Coordinates} {N : ℕ} (E : FormReadings D G N)

theorem read_ext {n m : ℕ} {f g : G.A n →L[ℂ] G.A m}
    (h : ∀ a, f (E.read n a) = g (E.read n a)) : f = g :=
  ContinuousLinearMap.ext (congrFun ((E.dense n).equalizer f.continuous g.continuous (funext h)))

theorem map_grade {n m : ℕ} {t : ℤ} {f : A →ₗ[ℂ] A} {F : G.A n →L[ℂ] G.A m}
    (hf : ∀ i a, a ∈ D.grade i → f a ∈ D.grade (i + t))
    (hF : ∀ a, F (E.read n a) = E.read m (f a)) :
    ∀ i x, x ∈ G.formDegree n i → F x ∈ G.formDegree m (i + t) := by
  intro i x hx
  change x ∈ F ⁻¹' (G.formDegree m (i + t) : Set (G.A m))
  refine closure_minimal ?_ ((E.closed m (i + t)).preimage F.continuous) (E.grade_dense n i hx)
  rintro _ ⟨a, ha, rfl⟩
  change F (E.read n a) ∈ G.formDegree m (i + t)
  rw [hF]
  exact E.grade m _ _ (hf i a ha)

/-- At level `n`, keep the form degrees strictly below `q`. -/
def cutoff (_ : FormReadings D G N) (n q : ℕ) : Submodule ℂ (G.A n) :=
  ⨆ (i : Fin (N + 1)) (_ : i.val < q), G.formDegree n i.val

theorem grade_le_cutoff (n q : ℕ) (i : Fin (N + 1)) (h : i.val < q) :
    G.formDegree n i.val ≤ E.cutoff n q := by
  unfold cutoff
  apply le_iSup_of_le i
  exact le_iSup (fun _ : i.val < q ↦ G.formDegree n i.val) h

theorem cutoff_mono (n : ℕ) : Monotone (E.cutoff n) := by
  intro q r h
  unfold cutoff
  exact iSup₂_le fun i hi ↦ E.grade_le_cutoff n r i (lt_of_lt_of_le hi h)

theorem cutoff_zero (n : ℕ) : E.cutoff n 0 = ⊥ := by
  apply bot_unique
  unfold cutoff
  exact iSup₂_le fun i hi ↦ (Nat.not_lt_zero i.val hi).elim

theorem cutoff_full (n : ℕ) : E.cutoff n (N + 1) = ⊤ := by
  apply top_le_iff.mp
  rw [← E.spans n]
  exact iSup_le fun i ↦ E.grade_le_cutoff n (N + 1) i i.isLt

/-- The degree-zero summand maps to zero, including when `N = 0`. -/
theorem lowers_cutoff {n : ℕ} {S : G.A n →L[ℂ] G.A n}
    (hs : ∀ i x, x ∈ G.formDegree n i → S x ∈ G.formDegree n (i + -1)) (q : ℕ) :
    E.cutoff n (q + 1) ≤ (E.cutoff n q).comap S.toLinearMap := by
  unfold cutoff
  apply iSup₂_le
  intro i hi x hx
  change S x ∈ E.cutoff n q
  have h := hs i.val x hx
  by_cases hz : i.val = 0
  · rw [hz, Nat.cast_zero, zero_add, E.negative, Submodule.mem_bot] at h
    rw [h]
    exact Submodule.zero_mem _
  · let j : Fin (N + 1) := ⟨i.val - 1, by omega⟩
    have hj : j.val < q := by dsimp [j]; omega
    have eq : (i.val : ℤ) + -1 = j.val := by dsimp [j]; omega
    rw [eq] at h
    exact E.grade_le_cutoff n q j hj h

theorem preserves_cutoff {n : ℕ} {V : G.A n →L[ℂ] G.A n}
    (hv : ∀ i x, x ∈ G.formDegree n i → V x ∈ G.formDegree n (i + 0)) (q : ℕ) :
    E.cutoff n q ≤ (E.cutoff n q).comap V.toLinearMap := by
  unfold cutoff
  apply iSup₂_le
  intro i hi x hx
  change V x ∈ E.cutoff n q
  have h := hv i.val x hx
  rw [add_zero] at h
  exact E.grade_le_cutoff n q i hi h

/-- The bounded extensions inherit the inverse equations, parametrix identity,
transition squares and filtration laws from the smooth algebra. -/
def regularizer (s u v k : A →ₗ[ℂ] A)
    (hs : ∀ i a, a ∈ D.grade i → s a ∈ D.grade (i + -1))
    (hu : ∀ i a, a ∈ D.grade i → u a ∈ D.grade (i + 0))
    (hv : ∀ i a, a ∈ D.grade i → v a ∈ D.grade (i + 0))
    (hk : ∀ i a, a ∈ D.grade i → k a ∈ D.grade (i + 0))
    (huv : ∀ a, u (v a) = a) (hvu : ∀ a, v (u a) = a)
    (hidentity : ∀ a, D.d (s a) + s (D.d a) = u a - k a)
    (dd S U V : ∀ n, G.A n →L[ℂ] G.A n) (K : ∀ n, G.A n →L[ℂ] G.A (n + 1))
    (hdd : ∀ n a, dd n (E.read n a) = E.read n (D.d a))
    (hS : ∀ n a, S n (E.read n a) = E.read n (s a))
    (hU : ∀ n a, U n (E.read n a) = E.read n (u a))
    (hV : ∀ n a, V n (E.read n a) = E.read n (v a))
    (hK : ∀ n a, K n (E.read n a) = E.read (n + 1) (k a)) : G.Regularizer where
  N := N
  d := dd
  S := S
  U := U
  V := V
  K := K
  S_degree n := E.map_grade hs (hS n)
  U_degree n := E.map_grade hu (hU n)
  V_degree n := E.map_grade hv (hV n)
  K_degree n := E.map_grade hk (hK n)
  S_compat n := by
    apply E.read_ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, hS, E.compat]
  U_compat n := by
    apply E.read_ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, hU, E.compat]
  K_compat n := by
    apply E.read_ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, hK, E.compat]
  UV n := by
    apply E.read_ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, hV, hU, huv, ContinuousLinearMap.id_apply]
  VU n := by
    apply E.read_ext
    intro a
    simp only [ContinuousLinearMap.comp_apply, hU, hV, hvu, ContinuousLinearMap.id_apply]
  identity n := by
    apply E.read_ext
    intro a
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, hdd, hS, hU, hK, E.compat]
    rw [← map_add, ← map_sub, hidentity]
  F := E.cutoff
  F_mono := E.cutoff_mono
  F_zero := E.cutoff_zero
  F_full := E.cutoff_full
  S_lowers n q _ _ hx := E.lowers_cutoff (E.map_grade hs (hS n)) q hx
  V_preserves n q _ hx := E.preserves_cutoff (E.map_grade hv (hV n)) q hx

end FormReadings
end HomDescent.Tower.Coordinates
