module

public import GlobalResolutions.BarChangeCases
public import GlobalResolutions.BarMarked
public import GlobalResolutions.BarOperation

@[expose] public section

/-!
# Curvature, Hom differential and composition in a family frame

The source formulas use the full relative forms, including their degree-zero
components. At object a the curvature is a new slot of degree two. The Hom
differential raises one morphism degree and the composition through a + 1
replaces two adjacent morphisms by their ordered product.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

open Change

variable {E R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {p k : ℕ}

/-- Curvature of the relative superconnection with structure form A. -/
def curvature (A : Forms E R p) : Forms E R p :=
  differential A + product 1 A A

/-- The source differential on a morphism of total degree m. -/
def homDifferential (m : ℤ) (target φ source : Forms E R p) : Forms E R p :=
  differential φ + product 1 target φ - (-1 : ℝ) ^ m • product m φ source

/-- Flatness on the closed simplex over x, in every ordinary form degree. -/
def FlatAt (f : Input k → Forms E R p) (x : E) : Prop :=
  ∀ a : Fin (k + 1), ∀ b t, t ∈ ordered p → curvature (f (.inl a)) b (x, t) = 0

variable (m : Fin k → ℤ) (f : Input k → Forms E R p)

/-- Inserting the curvature duplicates its object in the new list. -/
def curvatureTerm (a : Fin (k + 1)) (x : E) : R :=
  (-1 : ℝ) ^ (a.val : ℤ) •
    series ((dStruct a).degrees m 2) ((dStruct a).replace f (curvature (f (.inl a)))) x

/-- The rank of the changed morphism is the number of morphisms to its right. -/
def homTerm (a : Fin k) (x : E) : R :=
  (-1 : ℝ) ^ (beforeDegree m (1 + a.val) + a.val) •
    series ((dMap a).degrees m (m a + 1)) ((dMap a).replace f
      (homDifferential (m a) (f (.inl a.succ)) (f (.inr a)) (f (.inl a.castSucc)))) x

/-- Remove the object between the two composable morphisms. -/
def compositionTerm (a : Fin (k - 1)) (x : E) : R :=
  let i : Fin k := ⟨a.val + 1, by omega⟩
  let j : Fin k := ⟨a.val, by omega⟩
  let c := mapPair (k := k) a
  (-1 : ℝ) ^ (a.val : ℤ) •
    series (c.degrees m (m i + m j)) (c.replace f (product (m i) (f (.inr i)) (f (.inr j)))) x

def curvatureTerms (x : E) : R := ∑ a, curvatureTerm m f a x

def homTerms (x : E) : R := ∑ a, homTerm m f a x

def compositionTerms (x : E) : R := ∑ a, compositionTerm m f a x

/-- The curvature slot vanishes independently of its values outside the simplex. -/
theorem curvatureTerms_zero {x : E} (hflat : FlatAt f x) : curvatureTerms m f x = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [curvatureTerm, (dStruct a).series_zero _ f (hflat a), smul_zero]

theorem homTerms_zero (m : Fin 0 → ℤ) (f : Input 0 → Forms E R p) (x : E) :
    homTerms m f x = 0 := Finset.sum_eq_zero fun a _ => Fin.elim0 a

theorem compositionTerms_zero (m : Fin 0 → ℤ) (f : Input 0 → Forms E R p) (x : E) :
    compositionTerms m f x = 0 := Finset.sum_eq_zero fun a _ => Fin.elim0 a

theorem compositionTerms_one (m : Fin 1 → ℤ) (f : Input 1 → Forms E R p) (x : E) :
    compositionTerms m f x = 0 := Finset.sum_eq_zero fun a _ => Fin.elim0 a

end GlobalResolutions.Kernel.Bar
