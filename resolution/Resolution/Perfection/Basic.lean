module

public import Resolution.Germs

/-!
# Locally perfect modules

The image over the smooth functions of a polynomial matrix is *locally perfect* at a point when it
has a finite resolution by free modules of finite rank on some neighborhood of this point. The maps
of such a resolution are matrices of smooth functions on the neighborhood, and exactness is
exactness of the stalks at all its points.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

section Germs

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Opens X}

open scoped Classical in
/-- A smooth function on the open set `U`, extended by zero. -/
def extend (f : smoothOn U) (x : X) : ℝ := if h : x ∈ U then f.1 ⟨x, h⟩ else 0

theorem extend_of_mem (f : smoothOn U) {x : X} (h : x ∈ U) : extend f x = f.1 ⟨x, h⟩ :=
  dite_eq_left h

theorem smoothNear_extend (f : smoothOn U) (p : U) : SmoothNear (extend f) (p : X) := by
  obtain ⟨g, hg, e⟩ := f.2
  refine (SmoothNear.of_contDiffOn hg U.isOpen p.2).congr ?_
  filter_upwards [U.isOpen.mem_nhds p.2] with x hx
  exact (extend_of_mem f hx).trans (e ⟨x, hx⟩).symm

/-- The germ at a point of `U` of a smooth function on `U`. -/
def germOn (p : U) : smoothOn U →+* SmoothGerm (p : X) where
  toFun f := germAt (smoothNear_extend f p)
  map_one' := germAt_eq_iff (hg := .const 1) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    rw [extend_of_mem _ hx]
    rfl
  map_mul' f g := germAt_eq_iff
    (hg := (smoothNear_extend f p).mul (smoothNear_extend g p)) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    simp only [extend_of_mem _ hx]
    rfl
  map_zero' := germAt_eq_iff (hg := .const 0) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    rw [extend_of_mem _ hx]
    rfl
  map_add' f g := germAt_eq_iff
    (hg := (smoothNear_extend f p).add (smoothNear_extend g p)) |>.mpr <| by
    filter_upwards [U.isOpen.mem_nhds p.2] with x hx
    simp only [extend_of_mem _ hx]
    rfl

end Germs

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Opens E} {c m n : ℕ}

/-- The image of `A` over the smooth functions is locally perfect at `(s₀, y₀)`: on a neighborhood
`U` of this point it has a finite free resolution. The resolution consists of a matrix `P` and
matrices `D 0, D 1, …` of smooth functions on `U`, only finitely many of them of positive size. At
every point of `U` the columns of `P` generate the stalk of the image of `A`, and the sequence of
the stalks is exact. -/
def LocallyPerfect (A : Matrix (Fin m) (Fin n) (Poly V c)) (s₀ : V) (y₀ : Coord c) : Prop :=
  ∃ (U : Opens (E × Coord c)) (rank : ℕ → ℕ) (length : ℕ)
    (P : Matrix (Fin m) (Fin (rank 0)) (smoothOn U))
    (D : ∀ i, Matrix (Fin (rank i)) (Fin (rank (i + 1))) (smoothOn U)),
    ((s₀ : E), y₀) ∈ U ∧ (∀ i, length ≤ i → rank i = 0) ∧
      ∀ (s : V) (y : Coord c) (h : ((s : E), y) ∈ U),
        LinearMap.range (P.map (germOn ⟨_, h⟩)).mulVecLin = imageAt A s y ∧
        Function.Exact ((D 0).map (germOn ⟨_, h⟩)).mulVec (P.map (germOn ⟨_, h⟩)).mulVec ∧
        ∀ i, Function.Exact ((D (i + 1)).map (germOn ⟨_, h⟩)).mulVec
          ((D i).map (germOn ⟨_, h⟩)).mulVec

end Resolution
