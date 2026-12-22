module

public import GlobalResolutions.BarBlockInverse
public import GlobalResolutions.BarEdgeTransport
public import GlobalResolutions.BarVertexComplex

@[expose] public section

/-!
# The quasi-isomorphism on a framed edge

For each object position and each edge, the value of the object series
acts on the graded coordinate subspaces of that object. Forward transport
followed by the projection gives the inverse. Flatness makes the two
matrices chain maps between the actual vertex complexes.
-/

open CategoryTheory Set
open GlobalResolutions.Cohesive
open GlobalResolutions.Kernel.Twist
open scoped Simplicial Matrix.Norms.Operator

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FramedAt

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p} {x : E}
    (h : FramedAt obj grade path m f x)

include h

theorem edge_degree (a : Fin (k + 1)) (e : Face p 1) :
    (objectCochain obj path f x a).val 1 e.simplex ∈ Grading.shift obj grade 0 0 := by
  simpa using h.objectCochain_shift a 1 e.simplex

/-- The inverse products on a summand are both its projector. This holds
before imposing flatness, even for an empty summand. -/
theorem edge_inverse (a : Fin (k + 1)) (e : Face p 1)
    (hK : ContinuousOn (e.connection (f (.inl a)) x) (Icc 0 1))
    {U : ℝ → Matrix n n ℝ} (hU : TransportOn (Icc 0 1) (e.connection (f (.inl a)) x) U) :
    let R := (objectCochain obj path f x a).val 1 e.simplex
    let P := projector obj (path a)
    let S := P * U 1
    S ∈ matrixBlock obj (path a) (path a) ∧ S ∈ Grading.shift obj grade 0 0 ∧
      R * S = P ∧ S * R = P := by
  have he := objectCochain_edge_inverse obj path f x a e hK hU
  have hu := hU.invertible 1 (right_mem_Icc.mpr zero_le_one)
  exact block_inverse (h.objectCochain_block a 1 e.simplex) (h.edge_degree a e)
    (by rw [he, Ring.inverse_mul_cancel _ hu]) (by rw [he, Ring.mul_inverse_cancel _ hu])

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P)
    (hx : x ∈ P) (hflat : FlatAt f x) (a : Fin (k + 1)) (e : Face p 1)

/-- The last-to-first map on the two vertex complexes. -/
def edgeMap :
    blockComplex (h.vertex_differential hflat a (Prism.slice 1 0 (by decide) e.simplex)) ⟶
    blockComplex (h.vertex_differential hflat a (Prism.slice 0 0 (by decide) e.simplex)) :=
  blockComplexMap _ _ (h.objectCochain_block a 1 e.simplex) (h.edge_degree a e)
    (h.edge_chain hf hP hx hflat a e)

include hf hP hx hflat

theorem edgeMap_apply (i : ℤ) (v : blockSpace obj grade (path a) i) :
    ((h.edgeMap hf hP hx hflat a e).f i v).1 =
      ((objectCochain obj path f x a).val 1 e.simplex).mulVec v.val :=
  blockComplexMap_apply _ _ _ _ _ i v

/-- In the same frame the forward ODE produces the inverse chain map.
Its degree maps are the restrictions of the projected transport matrix. -/
theorem edge_isomorphism :
    let C₀ := blockComplex (h.vertex_differential hflat a (Prism.slice 0 0 (by decide) e.simplex))
    let C₁ := blockComplex (h.vertex_differential hflat a (Prism.slice 1 0 (by decide) e.simplex))
    ∃ U, TransportOn (Icc 0 1) (e.connection (f (.inl a)) x) U ∧
      ∃ iso : C₁ ≅ C₀, iso.hom = h.edgeMap hf hP hx hflat a e ∧
        ∀ (i : ℤ) (v : blockSpace obj grade (path a) i),
          (iso.inv.f i v).1 = (projector obj (path a) * U 1).mulVec v.val := by
  have hK := ((hf (.inl a)).connection hx e).continuousOn
  obtain ⟨U, hU⟩ := exists_transport (left_mem_Icc.mpr zero_le_one) hK
  obtain ⟨hS, hgS, hRS, hSR⟩ := h.edge_inverse a e hK hU
  have h₀ := h.vertex_differential hflat a (Prism.slice 0 0 (by decide) e.simplex)
  have h₁ := h.vertex_differential hflat a (Prism.slice 1 0 (by decide) e.simplex)
  have hRD := h.edge_chain hf hP hx hflat a e
  have hSD := block_inverse_intertwines h₀.block h₁.block hRS hSR hRD
  exact ⟨U, hU, blockComplexIso h₀ h₁ (h.objectCochain_block a 1 e.simplex)
    (h.edge_degree a e) hS hgS hRS hSR hRD hSD, rfl, fun _ _ => rfl⟩

/-- The edge requirement of Section 7 for every injective edge of the
given flat family, at the specified parameter. -/
theorem edge_quasiIso : QuasiIso (h.edgeMap hf hP hx hflat a e) := by
  obtain ⟨_, _, iso, he, _⟩ := h.edge_isomorphism hf hP hx hflat a e
  rw [← he]
  infer_instance

end GlobalResolutions.Kernel.Bar.FramedAt
