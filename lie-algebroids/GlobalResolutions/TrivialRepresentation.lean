module

public import GlobalResolutions.Representations

/-!
# The trivial representation

Let `S` be a smooth simplicial set over `M`, and let `F` be a finite-dimensional real vector space.
The trivial vector bundle with fibre `F` in degree `q` is a representation up to homotopy of `S`.
The transport along each edge is the identity of `F`, and all other components of `r` are zero.

The morphisms of degree `m` from this representation to itself are the functions `c` on the
`m`-simplices, with values in the linear maps `F → F`, which are smooth along the smooth families of
simplices and which vanish on the degenerate simplices. The differential is the alternating sum
`(D c)(σ) = ∑_{i=0}^{m+1} (-1)^i c(d_i σ)` over all faces. So for `F = ℝ` this is the complex of the
smooth normalized cochains of `S`.

## Main definitions

* `GradedBundle.trivial`: the trivial vector bundle in one degree.
* `BundleCochain.value`: the values of a cochain as linear maps `F → F`.
* `Rep.trivial`: the trivial representation.

## Main results

* `BundleCochain.isSmooth_iff_value`, `BundleCochain.isNormalized_iff_value`,
  `BundleCochain.mem_grade_iff_value`: the morphisms in terms of their values.
* `Rep.value_D_trivial`: the differential.
-/

@[expose] public section

open Bundle CategoryTheory
open scoped ContDiff Manifold Simplicial

noncomputable section

namespace GlobalResolutions

universe u v

open GradedBundle SmoothSimplicialSet BundleCochain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- The trivial vector bundle on `M` with fibre `F`, as a graded vector bundle in degree `q`. -/
def GradedBundle.trivial (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (q : ℤ) : GradedBundle.{v} I M where
  Index := PUnit
  degree _ := q
  Model _ := F
  Fiber _ := Bundle.Trivial M F

variable {S : SmoothSimplicialSet.{u} I M} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {q : ℤ} {n : ℕ}

instance : Unique (trivial I M F q).Index := inferInstanceAs (Unique PUnit)

namespace BundleCochain

/-- A linear map between two fibres of the trivial bundle is a linear map `F → F`. -/
def entry (y z : M) : (trivial I M F q).Hom (trivial I M F q) y z ≃ₗ[ℝ] (F →L[ℝ] F) where
  toFun f := f default default
  invFun c := fun _ _ => c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem entry_idHom (y : M) : entry y y ((trivial I M F q).idHom y) = .id ℝ F := by
  change (trivial I M F q).idHom y default default = _
  rw [idHom, Pi.single_eq_same]
  rfl

/-- The value of a cochain with values in the endomorphisms of the trivial bundle, as a linear map
`F → F`. -/
def value (α : BundleCochain S (trivial I M F q) (trivial I M F q)) (σ : S.space _⦋n⦌) :
    F →L[ℝ] F :=
  entry _ _ (α.val n σ)

/-- The cochain with the given values. -/
def ofValue (c : ∀ n, S.space _⦋n⦌ → F →L[ℝ] F) :
    BundleCochain S (trivial I M F q) (trivial I M F q) := ⟨fun n σ => (entry _ _).symm (c n σ)⟩

variable {α β : BundleCochain S (trivial I M F q) (trivial I M F q)}

theorem ext_value (h : ∀ n (σ : S.space _⦋n⦌), α.value σ = β.value σ) : α = β :=
  BundleCochain.ext (funext fun n => funext fun σ => (entry _ _).injective (h n σ))

theorem entry_app (σ : S.space _⦋n⦌) {y z : M} (hy : S.vertex (Fin.last n) σ = y)
    (hz : S.vertex 0 σ = z) : entry y z (α.app σ hy hz) = α.value σ := by
  subst hy hz
  rfl

theorem entry_comp {x y z : M} (g : (trivial I M F q).Hom (trivial I M F q) y z)
    (f : (trivial I M F q).Hom (trivial I M F q) x y) :
    entry x z (comp g f) = (entry y z g).comp (entry x y f) :=
  Fintype.sum_unique fun j => (g default j).comp (f j default)

theorem entry_twist {y z : M} (r : ℕ) (f : (trivial I M F q).Hom (trivial I M F q) y z) :
    entry y z (twist r f) = entry y z f := by
  change koszul ((q - q) * r) • entry y z f = _
  rw [sub_self, zero_mul, koszul_zero, one_smul]

/-- The product of cochains in terms of the values. There are no signs, because all values have the
internal degree zero. -/
theorem value_conv (σ : S.space _⦋n⦌) : (α ⋆ β).value σ = Raw.splits n fun p r h =>
    (α.value (Prism.slice 0 p (by omega) σ)).comp (β.value (Prism.slice p r h.le σ)) :=
  (Raw.map_splits (entry _ _) _).trans (Raw.splits_congr fun p r h => by
    rw [entry_comp, entry_twist, entry_app, entry_app])

/-- The value of `δα` is the alternating sum over the inner faces. -/
theorem value_differential (σ : S.space _⦋n + 1⦌) : (differential α).value σ =
    ∑ i : Fin n, (-1 : ℤ) ^ (i.val + 1) • α.value (S.space.δ i.castSucc.succ σ) := by
  rw [value, differential_val_succ, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, entry_app]

/-- A cochain with values in the endomorphisms of the trivial bundle is smooth if and only if its
values depend smoothly on the parameters of each smooth family of simplices. -/
theorem isSmooth_iff_value : α.IsSmooth ↔
    ∀ ⦃U : Raw.OpenChart⦄ ⦃n : ℕ⦄ ⦃x : U.domain → S.space _⦋n⦌⦄, S.IsSmooth x →
      ContMDiff 𝓘(ℝ, Fin U.dim → ℝ) 𝓘(ℝ, F →L[ℝ] F) ∞ fun t => α.value (x t) := by
  have h (y₀ y z₀ z : M) (φ : F →L[ℝ] F) : ContinuousLinearMap.inCoordinates F
      (Bundle.Trivial M F) F (Bundle.Trivial M F) y₀ y z₀ z φ = φ := by
    change ((Bundle.Trivial.trivialization M F).continuousLinearMapAt ℝ z).comp
      (φ.comp ((Bundle.Trivial.trivialization M F).symmL ℝ y)) = φ
    rw [Bundle.Trivial.continuousLinearMapAt_trivialization, Bundle.Trivial.symmL_trivialization]
    rfl
  refine forall₄_congr fun U n x hx => ⟨fun H t₀ => ?_, fun H t₀ j i => ?_⟩
  · exact (H t₀ default default).congr_of_eventuallyEq (.of_forall fun t => (h _ _ _ _ _).symm)
  · exact (H t₀).congr_of_eventuallyEq (.of_forall fun t => h _ _ _ _ _)

/-- A cochain with values in the endomorphisms of the trivial bundle has the total degree `m` if and
only if it vanishes on the simplices of all dimensions different from `m`. -/
theorem mem_grade_iff_value {m : ℤ} :
    α ∈ grade S _ _ m ↔ ∀ (n : ℕ) (σ : S.space _⦋n⦌), (n : ℤ) ≠ m → α.value σ = 0 := by
  refine forall₂_congr fun n σ => ⟨fun h hn => h default default ?_, fun h j i hn => h ?_⟩
  · change q - q ≠ _
    omega
  · change q - q ≠ _ at hn
    omega

/-- A cochain is normalized if and only if its values on the degenerate simplices are zero. -/
theorem isNormalized_iff_value : α.IsNormalized ↔
    ∀ (n : ℕ) (i : Fin (n + 1)) (σ : S.space _⦋n⦌), α.value (S.space.σ i σ) = 0 :=
  forall₃_congr fun _ _ _ => (entry _ _).map_eq_zero_iff.symm

/-- The cochain with the value `id` on edges and the value zero on all other simplices. -/
def edgeId : BundleCochain S (trivial I M F q) (trivial I M F q) :=
  ofValue fun n _ => if n = 1 then .id ℝ F else 0

theorem value_edgeId (σ : S.space _⦋n⦌) :
    (edgeId : BundleCochain S (trivial I M F q) _).value σ = if n = 1 then .id ℝ F else 0 := rfl

/-- The product with this cochain from the left is `σ ↦ α(d_0 σ)`. -/
theorem value_edgeId_conv (σ : S.space _⦋n + 1⦌) :
    (edgeId ⋆ α).value σ = α.value (S.space.δ 0 σ) := by
  have e : Prism.slice 1 n (by omega) σ = S.space.δ 0 σ := by
    refine congrArg (fun θ : ⦋n⦌ ⟶ ⦋n + 1⦌ => S.space.map θ.op σ) ?_
    ext j
    exact (Nat.add_comm 1 j).trans (by simp [SimplexCategory.δ])
  rw [value_conv, Raw.splits_eq_single (p := 1) (r := n) (Nat.add_comm 1 n)]
  · rw [value_edgeId, ite_eq_left rfl, ContinuousLinearMap.id_comp, e]
  · intro p r h hp
    rw [value_edgeId, ite_eq_right hp, ContinuousLinearMap.zero_comp]

/-- The product with this cochain from the right is `σ ↦ α(d_{n+1} σ)`. -/
theorem value_conv_edgeId (σ : S.space _⦋n + 1⦌) :
    (α ⋆ edgeId).value σ = α.value (S.space.δ (Fin.last (n + 1)) σ) := by
  have e : Prism.slice 0 n (by omega) σ = S.space.δ (Fin.last (n + 1)) σ := by
    refine congrArg (fun θ : ⦋n⦌ ⟶ ⦋n + 1⦌ => S.space.map θ.op σ) ?_
    ext j
    exact (Nat.zero_add j).trans (by simp [SimplexCategory.δ])
  rw [value_conv, Raw.splits_eq_single (p := n) (r := 1) rfl]
  · rw [value_edgeId, ite_eq_left rfl, ContinuousLinearMap.comp_id, e]
  · intro p r h hp
    rw [value_edgeId, ite_eq_right (by omega), ContinuousLinearMap.comp_zero]

end BundleCochain

namespace Rep

/-- The action of a linear map between two fibres of the trivial bundle. -/
theorem act_eq {y z : M} (f : (GradedBundle.trivial I M F q).Hom (.trivial I M F q) y z)
    (v : (GradedBundle.trivial I M F q).TotalFiber y) :
    act f v = fun _ => entry y z f (v default) :=
  funext fun j => Fintype.sum_unique fun i => f j i (v i)

variable (S F q) in
/-- The trivial representation with fibre `F` in degree `q`: the transport along each edge is the
identity of `F`, and the other components of `r` are zero. -/
def trivial : Rep.{u, v} S where
  bundle := .trivial I M F q
  r := edgeId
  smooth := isSmooth_iff_value.mpr fun _ _ _ _ => contMDiff_const
  degree := mem_grade_iff_value.mpr fun n σ h => ite_eq_right (by exact_mod_cast h)
  maurerCartan := ext_value fun n σ => by
    refine (?_ : (differential edgeId).value σ + (edgeId ⋆ edgeId).value σ = (0 : F →L[ℝ] F))
    cases n with
    | zero =>
      rw [value_conv, Raw.splits_zero_degree, value_edgeId, ite_eq_right Nat.zero_ne_one,
        ContinuousLinearMap.zero_comp]
      exact add_zero _
    | succ n =>
      rw [value_differential, value_edgeId_conv]
      simp only [value_edgeId]
      split_ifs with h
      · subst h
        simp
      · simp
  unital := ⟨fun x => (entry _ _).injective ((entry_app _ _ _).trans (entry_idHom _).symm),
    fun _ _ _ => rfl⟩
  quasiIso σ := by
    have h (x : S.space _⦋0⦌) {y : M} (hx : S.base x = y) :
        (edgeId (S := S) (F := F) (q := q)).atVertex x hx = 0 :=
      (entry _ _).injective ((entry_app _ _ _).trans rfl)
    rw [h, h]
    refine ⟨fun v _ ⟨w, hw⟩ => ⟨0, ?_⟩, fun w _ => ⟨fun i => w i, act_zero _, 0, ?_⟩⟩
    · rw [act_zero] at hw ⊢
      exact (act_eq _ v).symm.trans hw
    · rw [act_zero, add_zero]
      exact (act_eq (edgeId.val 1 σ) fun i => w i).symm

/-- The differential of the complex of the endomorphisms of the trivial representation is the
alternating sum over all faces. -/
theorem value_D_trivial {m : ℕ} {α : BundleCochain S (.trivial I M F q) (.trivial I M F q)}
    (σ : S.space _⦋m + 1⦌) : (D (trivial S F q) (trivial S F q) m α).value σ =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ i.val • α.value (S.space.δ i σ) := by
  refine (?_ : (differential α).value σ + (edgeId ⋆ α).value σ -
    koszul m • (α ⋆ edgeId).value σ = _)
  rw [value_differential, value_edgeId_conv, value_conv_edgeId, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, koszul_natCast]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
    Fin.succ_last, pow_succ, mul_neg, mul_one, neg_smul]
  abel

end Rep

end GlobalResolutions
