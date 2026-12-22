module

public import GlobalResolutions.BarObjectCochain
public import GlobalResolutions.BarVertex
public import GlobalResolutions.TwistFamilies

@[expose] public section

/-!
# Values of the auxiliary cochains on injective faces

On every positive-dimensional face the Taylor component is the signed
integral series of the restricted inputs. The one-object frame adds the
identity on each edge. At vertices only the zero-form components survive.
-/

open GlobalResolutions.Kernel.Twist
open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar

variable {p d k l : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem faceSeries_taylor (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)
    (e : Face p (d + 1)) :
    (faceSeries m f x).val (d + 1) e.simplex = taylor m (fun i => e.pull (f i)) x :=
  faceSeries_apply m f x e

theorem faceSeries_vertex_object (m : Fin 0 → ℤ) (f : Input 0 → Forms E A p) (x : E)
    (e : Face p 0) :
    (faceSeries m f x).val 0 e.simplex = f (.inl 0) 0 (x, vertex (e.vertices 0)) ![] := by
  rw [faceSeries_apply, series_vertex_object, Face.pull_vertex]

theorem faceSeries_vertex_unary (m : Fin 1 → ℤ) (f : Input 1 → Forms E A p) (x : E)
    (e : Face p 0) :
    (faceSeries m f x).val 0 e.simplex = f (.inr 0) 0 (x, vertex (e.vertices 0)) ![] := by
  rw [faceSeries_apply, series_vertex_unary, Face.pull_vertex]

theorem faceSeries_vertex_higher (m : Fin k → ℤ) (f : Input k → Forms E A p) (x : E)
    (e : Face p 0) (hk : 2 ≤ k) : (faceSeries m f x).val 0 e.simplex = 0 := by
  rw [faceSeries_apply, series_vertex_higher _ _ _ hk]

variable {n : Type*} [DecidableEq n]

theorem projector_singleton (obj : n → Fin 1) (a : Fin 1) : projector obj a = 1 := by
  simp [projector, Fin.eq_zero]

variable [Fintype n]

theorem objectCochain_vertex (obj : n → Fin (l + 1)) (path : Fin (k + 1) → Fin (l + 1))
    (f : Input k → Forms E (Matrix n n ℝ) p) (x : E) (a : Fin (k + 1)) (e : Face p 0) :
    (objectCochain obj path f x a).val 0 e.simplex =
      f (.inl a) 0 (x, vertex (e.vertices 0)) ![] := by
  rw [objectCochain, Raw.Cochain.add_val, objectFaceSeries, faceSeries_vertex_object]
  exact zero_add _

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E}

/-- In a full frame for one object, the edge projector supplies the
length-zero term of the original object series. -/
theorem objectCochain_objectValue (obj : n → Fin 1) (m : Fin 0 → ℤ)
    (f : Input 0 → Forms E (Matrix n n ℝ) p) (e : Face p (d + 1))
    (hf : SmoothPositive P (fun i => e.pull (f i))) {x : E} (hx : x ∈ P) :
    (objectCochain obj id f x 0).val (d + 1) e.simplex =
      objectValue m (fun i => e.pull (f i)) x := by
  rw [objectCochain, Raw.Cochain.add_val, objectFaceSeries_zero m, faceSeries_taylor,
    objectValue_eq m _ hf hx]
  simp [projectorEdge, projector_singleton]

end GlobalResolutions.Kernel.Bar
