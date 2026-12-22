module

public import Submersion.Formal.Coefficients
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Flatness of power series with arbitrary coefficient spaces

A fixed list of generators of the scalar syzygies works for
every parameter. Projecting arbitrary scalar solutions back to
the coefficient subspace gives the required factorization.
-/

@[expose] public section

noncomputable section

open Set

namespace Submersion.Formal

variable {A : Type} [CommRing A] {q s : ℕ}

def relations (a : Fin q → A) : Submodule A (Fin q → A) where
  carrier := {v | ∑ i, a i * v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, a i * (x i + y i) = 0
    simp only [mul_add, Finset.sum_add_distrib, show ∑ i, a i * x i = 0 from hx,
      show ∑ i, a i * y i = 0 from hy, add_zero]
  smul_mem' := by
    intro r x hx
    change ∑ i, a i * (r * x i) = 0
    simp_rw [mul_left_comm (a _) r, ← Finset.mul_sum, show ∑ i, a i * x i = 0 from hx, mul_zero]

theorem span_columns {v : Fin q → A} {c : Fin s → Fin q → A} :
    v ∈ Submodule.span A (range c) ↔ ∃ h : Fin s → A, ∀ i, v i = ∑ j, c j i * h j := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro h
  rw [eq_comm, funext_iff]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem relation_columns [IsNoetherianRing A] (a : Fin q → A) :
    ∃ s : ℕ, ∃ C : Fin q → Fin s → A, (∀ j, ∑ i, a i * C i j = 0) ∧
      ∀ v : Fin q → A, (∑ i, a i * v i) = 0 → ∃ h : Fin s → A, ∀ i, v i = ∑ j, C i j * h j := by
  obtain ⟨s, c, e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (relations a))
  refine ⟨s, fun i j ↦ c j i, ?_, ?_⟩
  · intro j
    change c j ∈ relations a
    rw [← e]
    exact Submodule.subset_span (mem_range_self _)
  intro v h
  exact span_columns.mp (e.symm ▸ (show v ∈ relations a from h))

variable {k X : Type} [Field k] (σ : Type) [Finite σ]

theorem flat_series (W : Submodule k (X → k)) :
    Module.Flat (MvPowerSeries σ k) (series σ W) := by
  rw [Module.Flat.iff_forall_isTrivialRelation]
  intro l a B h
  obtain ⟨s, C, ker, rep⟩ := relation_columns a
  have pt (x : X) : ∃ u : Fin s → MvPowerSeries σ k, ∀ i, (B i).val x = ∑ j, C i j * u j := by
    apply rep (fun i ↦ (B i).val x)
    have e := congrArg (series σ W).subtype h
    rw [map_sum, map_zero] at e
    have z := congrFun e x
    rw [Finset.sum_apply] at z
    exact z
  obtain ⟨H, regular, eq⟩ := solve W C (fun i ↦ (B i).val) (fun i ↦ (B i).property) pt
  refine ⟨s, C, fun j ↦ ⟨H j, regular j⟩, ?_, ker⟩
  intro i
  apply (series σ W).injective_subtype
  rw [map_sum]
  funext x
  rw [Finset.sum_apply]
  exact eq _ _

def evaluate (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    V →ₗ[k] (Module.Dual k V → k) where
  toFun v l := l v
  map_add' u v := funext fun l ↦ l.map_add u v
  map_smul' r u := funext fun l ↦ l.map_smul r u

variable (k) (V : Type) [AddCommGroup V] [Module k V]

/-- A realization of V-valued series by testing against linear forms.
Its module structure is the scalar convolution action. -/
abbrev VectorSeries := ↥(series σ (evaluate k V).range)

def pack (f : (σ →₀ ℕ) → V) : VectorSeries k σ V :=
  ⟨fun l d ↦ l (f d), fun d ↦ ⟨f d, rfl⟩⟩

omit [Finite σ] in
theorem pack_bijective : Function.Bijective (pack k σ V) := by
  constructor
  · intro f g h
    funext d
    apply Module.eval_apply_injective k
    apply LinearMap.ext
    intro l
    exact congrArg (fun u : VectorSeries k σ V ↦ MvPowerSeries.coeff d (u.val l)) h
  intro F
  have data (d) : ∃ v : V, evaluate k V v = coefficient d F.val := F.property d
  choose f eq using data
  exact ⟨f, Subtype.ext (series_ext eq)⟩

theorem vector_series_flat : Module.Flat (MvPowerSeries σ k) (VectorSeries k σ V) :=
  flat_series σ (evaluate k V).range

end Submersion.Formal
