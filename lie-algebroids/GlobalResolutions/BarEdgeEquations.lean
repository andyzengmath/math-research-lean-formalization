module

public import GlobalResolutions.BarEdgeWords
public import GlobalResolutions.BarFramedEquations

@[expose] public section

/-!
# Equations on all edges in a fixed frame

The word identity on every edge uses the actual pullback of the original
family. In dimension at most one this discharges the entire word premise.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff)

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {x : E}

section Faces

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (hf : ∀ i, SmoothForms P (f i)) (hx : x ∈ P)

include hf hx

/-- The remaining word premise involves only faces of dimension at least two. -/
theorem faceWordIdentities_iff_higher :
    FaceWordIdentities m f x ↔
      ∀ {q : ℕ} (e : Face p q), 2 ≤ q → ∀ z : ExpansionIndex q k, Contributing z →
        outputWord m (fun i => e.pull (f i)) z x = inputWord m (fun i => e.pull (f i)) z x := by
  constructor
  · intro h q e hq
    exact h e (by omega)
  intro h q e hq z hz
  by_cases h₂ : 2 ≤ q
  · exact h e h₂ z hz
  have : q = 1 := by omega
  subst q
  exact edge_word m _ (fun i => (hf i).pull e) hx z

theorem faceWordIdentities_of_le_one (hp : p ≤ 1) : FaceWordIdentities m f x := by
  rw [faceWordIdentities_iff_higher m f hf hx]
  intro q e hq
  have := e.dim_le
  omega

/-- On every vertex and edge of a simplex of any dimension, the
unrestricted cochains satisfy the component equation. -/
theorem cochain_equation_face [FiniteDimensional ℝ E] (hP : UniqueDiffOn ℝ P)
    (hflat : FlatAt f x) {q : ℕ} (e : Face p q) (hq : q ≤ 1) :
    (targetCochain m f x).val q e.simplex =
      (homCochain m f x + compositionCochain m f x).val q e.simplex := by
  rw [targetCochain_apply, Raw.Cochain.add_val, homCochain_apply m f hf hx,
    compositionCochain_apply]
  refine outputSum_of_flat m _ (fun i => (hf i).pull e) hP hx (hflat.pull hf hx e) ?_
  intro hpos z _
  have : q = 1 := by omega
  subst q
  exact edge_word m _ (fun i => (hf i).pull e) hx z

end Faces

namespace FramedAt

variable {l : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} [FiniteDimensional ℝ E]

section Objects

variable {path : Fin (k + 1) → Fin (l + 1)} {m : Fin k → ℤ}
    {f : Input k → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hflat : FlatAt f x) (hp : p ≤ 1)

include h hf hP hx hflat hp

/-- The vertex and edge components of the object curvature vanish. -/
theorem object_mc_of_le_one (a : Fin (k + 1)) :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x a
    Raw.differential r + r * r = 0 :=
  h.object_mc hf hP hx hflat a
    (faceWordIdentities_of_le_one _ _ (fun _ => hf (.inl a)) hx hp)

omit hp in
/-- On an arbitrary edge of the parent simplex the object value
intertwines the two vertex differentials, from last vertex to first. -/
theorem edge_chain (a : Fin (k + 1)) (e : Face p 1) :
    let r := objectCochain obj path f x a
    r.val 1 e.simplex * r.val 0 (Prism.slice 1 0 (by decide) e.simplex) =
      r.val 0 (Prism.slice 0 0 (by decide) e.simplex) * r.val 1 e.simplex := by
  let _ := matrixCoeff ℝ grade
  have hz : FlatAt (k := 0) (fun _ => f (.inl a)) x := fun _ => hflat a
  have he := cochain_equation_face (Fin.elim0 : Fin 0 → ℤ) _ (fun _ => hf (.inl a))
    hx hP hz e le_rfl
  rw [(h.object a).targetCochain_curvature] at he
  unfold homCochain compositionCochain at he
  rw [Finset.sum_eq_zero (fun i _ => Fin.elim0 i), Finset.sum_eq_zero (fun i _ => Fin.elim0 i),
    add_zero] at he
  let r := objectCochain obj path f x a
  change (Raw.differential r + r * r).val 1 e.simplex = 0 at he
  apply Eq.symm
  simpa [r, Raw.Cochain.mul_val_homogeneous (h.objectCochain_grade a),
    Prism.innerCochain, Prism.inner, Raw.splits_succ_left, Prism.cochainProduct,
    neg_add_eq_zero] using he

end Objects

variable {path : Fin (k + 2) → Fin (l + 1)} {m : Fin (k + 1) → ℤ}
    {f : Input (k + 1) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hf : ∀ i, SmoothForms P (f i)) (hP : UniqueDiffOn ℝ P) (hx : x ∈ P)
    (hflat : FlatAt f x) (hp : p ≤ 1)

include h hf hP hx hflat hp

/-- On vertices and edges the Taylor equation holds in every positive
arity, using the twisting objects of the two endpoints. -/
theorem taylor_equation_D_of_le_one :
    letI := matrixCoeff ℝ grade
    let C := Raw.algebra (Δ[p] : SSet.{0}) (Matrix n n ℝ)
    let V := fun a => h.twisting hf hP hx hflat a
      (faceWordIdentities_of_le_one _ _ (fun _ => hf (.inl a)) hx hp)
    C.D (V (Fin.last _)) (V 0) (outputDegree m) (faceSeries m f x) +
        (∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
          (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)) =
      homCochain m f x + compositionCochain m f x :=
  h.taylor_equation hf hP hx hflat (faceWordIdentities_of_le_one m f hf hx hp)

omit hp in
/-- The Taylor equation evaluated on a vertex or an edge of any parent simplex. -/
theorem taylor_equation_face {q : ℕ} (e : Face p q) (hq : q ≤ 1) :
    letI := matrixCoeff ℝ grade
    let r := objectCochain obj path f x
    let v := faceSeries m f x
    (Raw.differential v + r (Fin.last _) * v - koszul (outputDegree m) • (v * r 0) +
      ∑ i : Fin k, koszul (cutExponent m i.succ.castSucc) •
        (frontSeries m f x i.succ.castSucc * backSeries m f x i.succ.castSucc)).val q e.simplex =
      (homCochain m f x + compositionCochain m f x).val q e.simplex := by
  let _ := matrixCoeff ℝ grade
  have he := cochain_equation_face m f hf hx hP hflat e hq
  rw [h.targetCochain_differential] at he
  exact he

end FramedAt

end GlobalResolutions.Kernel.Bar
