module

public import GlobalResolutions.ScalarCut
public import GlobalResolutions.EndpointValues

@[expose] public section

/-!
# Cuts at the two end vertices

At either end of a positive-dimensional simplex the two faces
are a vertex and the whole simplex. The vertex can carry only one
letter. Its position determines the order of multiplication.
-/

open GlobalResolutions.Kernel.Upper

namespace GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar

variable {n d p k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem whole_pull (e : Bar.Face p p) (g : Bar.Form E A p k) :
    e.pullForm g = g := by
  have hv (i : Fin (p + 1)) : e.vertices i = i :=
    le_antisymm (e.vertices.strictMono.le_id i) (e.vertices.strictMono.id_le i)
  have hm (t : Times p) : e.map t = t := by
    funext i
    apply e.map_between
    · rw [hv]
    · rw [hv]
      exact Fin.castSucc_lt_succ
  have hl (t : Times p) : e.linear t = t := by
    have h : e.linear t = e.map t - e.map 0 := by simp [Bar.Face.map_eq_linear_add]
    rw [h, hm, hm, sub_zero]
  funext z
  ext v
  change g (z.1, e.map z.2) (fun i => e.linear (v i)) = g z v
  simp only [hm, hl]

theorem vertex_pull (e : Bar.Face (d + 1) 0) (g : Coefficient E A d k) (x : E) :
    e.pullForm g (x, 0) 0 = Endpoint.vertexValue g x (e.vertices 0) := by
  change g (x, e.map 0) (e.linear ∘ (0 : Fin k → Times 0)) = _
  rw [e.map_eq_linear_add, map_zero, zero_add, Endpoint.vertexValue]
  exact congrArg (g _) (funext fun _ => map_zero e.linear)

variable {q : Fin (n + 1) → ℕ} (f : ∀ i, Coefficient E A d (q i)) (x : E)

private theorem first_split {l r : ℕ} (hn : l + r = n + 1) (hl : l = 1) :
    splitProduct hn (Nat.zero_add (d + 1)) f x = Endpoint.firstProduct f x := by
  subst l
  have hr : r = n := by omega
  subst r
  have hs : Fin.cast hn ∘ Fin.natAdd 1 = fun j : Fin n => j.succ := by
    funext j
    apply Fin.ext
    simp
  have hv : (castTarget (Nat.zero_add (d + 1)) (Bar.Face.front 0 (d + 1))).vertices 0 = 0 := by
    apply Fin.ext
    simp
  rw [splitProduct, component_single, component_succ, Endpoint.firstProduct]
  simp_rw [vertex_pull, hv, whole_pull]
  change Endpoint.vertexValue (f 0) x 0 *
    wordIntegral (q := q ∘ (Fin.cast hn ∘ Fin.natAdd 1))
      (fun j => f ((Fin.cast hn ∘ Fin.natAdd 1) j)) x = _
  rw [hs]

/-- The first vertex evaluates the initial letter on the left of the tail integral. -/
theorem cutAt_first (i : Fin n) :
    cutAt f x i 0 = if i.val = 0 then Endpoint.firstProduct f x else 0 := by
  change splitProduct (split_length i.succ.castSucc) (Nat.zero_add (d + 1)) f x = _
  by_cases h : i.val = 0
  · rw [ite_eq_left h]
    exact first_split f x _ (by simp [h])
  · rw [ite_eq_right h, splitProduct, component_vertex_zero _ _ (by simp [h]), zero_mul]

private theorem last_split {l r b : ℕ} (hn : l + r = n + 1) (hp : d + 1 + b = d + 1) :
    splitProduct hn hp f x = if l = n then Endpoint.lastProduct f x else 0 := by
  obtain rfl := Nat.add_eq_left.mp hp
  by_cases h : l = n
  · subst l
    have hr : r = 1 := by omega
    subst r
    rw [ite_eq_left rfl, splitProduct, component_succ, component_single]
    change wordIntegral (q := fun i : Fin n => q i.castSucc)
        (fun i => (Bar.Face.front (d + 1) 0).pullForm (f i.castSucc)) x *
      (Bar.Face.back (d + 1) 0).pullForm (f (Fin.last n)) (x, 0) 0 = _
    simp only [whole_pull, vertex_pull, Endpoint.lastProduct]
    rfl
  · have hr : r ≠ 1 := by omega
    rw [ite_eq_right h, splitProduct, component_vertex_zero _ _ hr, mul_zero]

/-- The last vertex evaluates the final letter on the right of the initial integral. -/
theorem cutAt_last (i : Fin n) :
    cutAt f x i (Fin.last (d + 1)) = if i.val + 1 = n then Endpoint.lastProduct f x else 0 :=
  last_split f x (split_length i.succ.castSucc) (split_length (Fin.last (d + 1)))

end GlobalResolutions.Kernel.TimeShuffle.Raw.Scalar
