module

public import GlobalResolutions.BarObjectUnit
public import GlobalResolutions.BarVertexComplex
public import GlobalResolutions.BarOriginalFaces

@[expose] public section

/-!
# Integrals, face assignments and the map of vertex complexes

The integral exists already for the marked zero-form calculation.
One can retain the original degree indices on a smaller face.
On a vertex, the unary identity acts by the identity chain map of
the summand complex, including when the summand has rank zero.
-/

open CategoryTheory MeasureTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Kernel.Twist.Grading

namespace GlobalResolutions.Kernel.Bar

variable {E : Type*} {x : E} {p : ℕ}

section Integrals

open TimeShuffle

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {d N k : ℕ}

theorem integrable_topValue_zeroForm {I : Type*} (f : Components I E A d) (l : Fin N → I)
    (i : Fin N) (h : ZeroFormAt (f (l i)) x) (a : Fin N → Fin (d + 2)) (b : ℕ) :
    Integrable (fun t => TimeShuffle.Raw.topValue (q := fun j => (a j).val)
      (fun j => f (l j) (a j)) b x t) (measure N d) :=
  (integrable_zero _ A _).congr ((topValue_zeroForm_ae f l i h a b).mono fun _ ht => ht.symm)

theorem hasSum_expanded_zeroForm (m : Fin k → ℤ) {f : Input k → Forms E A p}
    (i : Fin k) (h : ZeroFormAt (f (.inr i)) x) (hp : 0 < p) :
    HasSum (fun z => expanded m f z x) 0 := by
  simp_rw [expanded_zeroForm m i h hp]
  exact hasSum_zero

/-- If an ambient degree is too large for the face, its pullback already
vanishes. Otherwise use the same marked letter in the restricted word. -/
theorem Face.originalExpanded_zeroForm (e : Face p (d + 1)) (m : Fin k → ℤ)
    {f : Input k → Forms E A p} (i : Fin k) (h : ZeroFormAt (f (.inr i)) x)
    (z : ExpansionIndex p k) : e.originalExpanded m f z x = 0 := by
  obtain ⟨j, a⟩ := z
  by_cases ha : a ∈ Set.range (degreeEmbedding e.dim_le (blocks j).length)
  · obtain ⟨b, rfl⟩ := ha
    rw [e.originalExpanded_embed m f j b]
    exact expanded_zeroForm m (f := fun u => e.pull (f u)) i (h.pull e) (Nat.succ_pos _) ⟨j, b⟩
  · exact congrFun (e.originalExpanded_zero m f j a ha) x

end Integrals

variable {n : Type*} [Fintype n] [DecidableEq n] {l : ℕ} {obj : n → Fin (l + 1)}
    {grade : n → ℤ} {a : Fin (l + 1)} {D : Matrix n n ℝ}

theorem blockComplexMap_projector (hD : BlockDifferential obj grade a D) :
    blockComplexMap hD hD (projector_mem_matrixBlock obj a) (projector_mem_shift obj grade a)
      ((projector_mul_of_mem_matrixBlock hD.block).trans
        (mul_projector_of_mem_matrixBlock hD.block).symm) = 𝟙 (blockComplex hD) := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ConcreteCategory.hom_ext
  intro v
  apply Subtype.ext
  change (projector obj a).mulVec v.val = v.val
  exact projector_mulVec v

/-- The actual unary value induces the identity chain map on the complex
of the same object at the same vertex. -/
theorem FramedAt.identity_chainMap {k : ℕ} {path : Fin (k + 1) → Fin (l + 1)}
    {m : Fin k → ℤ} {f : Input k → Forms E (Matrix n n ℝ) p}
    (h : FramedAt obj grade path m f x) (hflat : FlatAt f x)
    (i : Fin (k + 1)) (σ : (Δ[p] : SSet.{0}) _⦋0⦌) :
    let d := (objectCochain obj path f x i).val 0 σ
    let hD := h.vertex_differential hflat i σ
    let u := (faceSeries 0 (unaryConstant (f (.inl i)) (projector obj (path i))) x).val 0 σ
    ∃ (hb : u ∈ matrixBlock obj (path i) (path i)) (hg : u ∈ shift obj grade 0 0)
      (hd : u * d = d * u), blockComplexMap hD hD hb hg hd = 𝟙 (blockComplex hD) := by
  have hD := h.vertex_differential hflat i σ
  rw [faceSeries_identity]
  exact ⟨projector_mem_matrixBlock obj (path i), projector_mem_shift obj grade (path i),
    (projector_mul_of_mem_matrixBlock hD.block).trans
      (mul_projector_of_mem_matrixBlock hD.block).symm,
    blockComplexMap_projector hD⟩

end GlobalResolutions.Kernel.Bar
