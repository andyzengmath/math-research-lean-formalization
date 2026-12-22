module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Formal series with coefficients in a linear space of functions

An arbitrary linear projection onto the coefficient space commutes
with formal multiplication by a scalar series. This splits the
module from the product of copies of the scalar power series ring.
-/

@[expose] public section

noncomputable section

open Set

namespace Submersion.Formal

open MvPowerSeries

variable {k X σ : Type} [Field k]

def coefficient (d : σ →₀ ℕ) :
    (X → MvPowerSeries σ k) →ₗ[k] (X → k) where
  toFun f x := coeff d (f x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coefficient_mul [DecidableEq σ] (d : σ →₀ ℕ) (a : MvPowerSeries σ k)
    (f : X → MvPowerSeries σ k) :
    coefficient d (a • f) =
      ∑ p ∈ Finset.antidiagonal d, (coeff p.1 a) • coefficient p.2 f := by
  funext x
  change coeff d (a * f x) = _
  rw [coeff_mul, Finset.sum_apply]
  rfl

def series (σ : Type) (W : Submodule k (X → k)) :
    Submodule (MvPowerSeries σ k) (X → MvPowerSeries σ k) where
  carrier := {f | ∀ d, coefficient d f ∈ W}
  zero_mem' d := by rw [map_zero]; exact W.zero_mem
  add_mem' := by
    intro f g hf hg d
    rw [map_add]
    exact W.add_mem (hf d) (hg d)
  smul_mem' := by
    classical
    intro a f hf d
    rw [coefficient_mul]
    exact W.sum_mem fun p _ ↦ W.smul_mem _ (hf _)

theorem series_iff (W : Submodule k (X → k)) (f : X → MvPowerSeries σ k) :
    f ∈ series σ W ↔ ∀ d, coefficient d f ∈ W := Iff.rfl

theorem series_ext {f g : X → MvPowerSeries σ k}
    (e : ∀ d, coefficient d f = coefficient d g) : f = g := by
  funext x
  apply MvPowerSeries.ext
  intro d
  exact congrFun (e d) x

variable (W : Submodule k (X → k))

def projectCoeff := W.subtype.comp W.subtype.leftInverse

theorem projectCoeff_of_mem {u : X → k} (h : u ∈ W) : projectCoeff W u = u := by
  exact congrArg W.subtype (W.subtype.leftInverse_apply_of_inj W.ker_subtype ⟨u, h⟩)

def project (f : X → MvPowerSeries σ k) : X → MvPowerSeries σ k :=
  fun x d ↦ projectCoeff W (coefficient d f) x

theorem project_coefficient (d : σ →₀ ℕ) (f : X → MvPowerSeries σ k) :
    coefficient d (project W f) = projectCoeff W (coefficient d f) := rfl

theorem project_mem (f : X → MvPowerSeries σ k) : project W f ∈ series σ W :=
  fun d ↦ (W.subtype.leftInverse (coefficient d f)).property

theorem project_of_mem {f : X → MvPowerSeries σ k} (h : f ∈ series σ W) :
    project W f = f :=
  series_ext fun d ↦ projectCoeff_of_mem W (h d)

def retraction (σ : Type) :
    (X → MvPowerSeries σ k) →ₗ[MvPowerSeries σ k] (X → MvPowerSeries σ k) where
  toFun := project W
  map_add' f g := by
    apply series_ext
    intro d
    simp only [project_coefficient, map_add]
  map_smul' a f := by
    classical
    apply series_ext
    intro d
    simp only [RingHom.id_apply, project_coefficient, coefficient_mul, map_sum, map_smul]

theorem solve {q s : ℕ} (C : Fin q → Fin s → MvPowerSeries σ k)
    (B : Fin q → X → MvPowerSeries σ k) (smooth : ∀ i, B i ∈ series σ W)
    (pointwise : ∀ x, ∃ h : Fin s → MvPowerSeries σ k, ∀ i, B i x = ∑ j, C i j * h j) :
    ∃ H : Fin s → X → MvPowerSeries σ k, (∀ j, H j ∈ series σ W) ∧
      ∀ i x, B i x = ∑ j, C i j * H j x := by
  choose h eq using pointwise
  let G (j : Fin s) (x : X) := h x j
  refine ⟨fun j ↦ project W (G j), fun _ ↦ project_mem _ _, ?_⟩
  intro i x
  have e : B i = ∑ j, C i j • G j := by
    funext t
    rw [Finset.sum_apply]
    exact eq t i
  have p : retraction W σ (B i) = B i := project_of_mem _ (smooth i)
  have r := (congrArg (retraction W σ) e).symm.trans p
  rw [map_sum] at r
  simp_rw [map_smul] at r
  have val := congrFun r.symm x
  rw [Finset.sum_apply] at val
  exact val

end Submersion.Formal
