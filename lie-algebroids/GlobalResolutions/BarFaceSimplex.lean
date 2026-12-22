module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.RawCochains
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

@[expose] public section

/-!
# Face data on the standard simplex

We evaluate at the identity simplex. Every omitted vertex and every
consecutive block occurring in its coboundary and products is an
injective face. No value on a degenerate simplex enters this calculation.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p q : ℕ} {A E : Type*}

namespace Face

/-- The identity face of the ordered simplex. -/
def whole (p : ℕ) : Face p p := ⟨OrderEmbedding.ofStrictMono id strictMono_id⟩

@[simp] theorem map_whole (x : Times p) : (whole p).map x = x := by
  funext i
  exact map_between (whole p) x (j := i) le_rfl (Fin.castSucc_lt_succ (i := i))

@[simp] theorem linear_whole (x : Times p) : (whole p).linear x = x := by
  have h : vertex (0 : Fin (p + 1)) = 0 := by
    funext i
    simp [vertex]
  have e := (whole p).map_eq_linear_add x
  change _ = _ + vertex (0 : Fin (p + 1)) at e
  rw [map_whole, h, add_zero] at e
  exact e.symm

@[simp] theorem pull_whole [NormedAddCommGroup A] [NormedSpace ℝ A] (f : Forms E A p) :
    (whole p).pull f = f := by
  funext a ⟨x,t⟩
  ext v
  rw [pull_apply, map_whole]
  simp only [linear_whole]
  rfl

/-- View an ordered face as a nondegenerate simplex of the standard simplicial set. -/
def simplex (e : Face p q) : (Δ[p] : SSet.{0}) _⦋q⦌ :=
  SSet.stdSimplex.objMk e.vertices.toOrderHom

@[simp] theorem simplex_apply (e : Face p q) (i : Fin (q + 1)) :
    e.simplex i = e.vertices i := rfl

/-- The simplex at which the equations of Section 9 are evaluated. -/
abbrev top (p : ℕ) := (whole p).simplex

@[simp] theorem top_apply (i : Fin (p + 1)) : top p i = i := rfl

theorem omit_top (i : Fin (p + 2)) :
    (Δ[p + 1] : SSet.{0}).δ i (top (p + 1)) = (omitVertex i).simplex := by
  apply SSet.stdSimplex.ext
  intro j
  rfl

theorem front_top (p q : ℕ) : Prism.slice 0 p (by omega) (top (p + q)) =
    (front p q).simplex := by
  apply SSet.stdSimplex.ext
  intro j
  exact Fin.ext (Nat.zero_add _)

theorem back_top (p q : ℕ) : Prism.slice p q le_rfl (top (p + q)) =
    (back p q).simplex := by
  apply SSet.stdSimplex.ext
  intro j
  rfl

/-- Extend face data by zero for the purpose of evaluating on injective
simplices. This auxiliary cochain is only read on the given faces. -/
def onFaces [Zero A] (v : ∀ {q : ℕ}, Face p q → A) :
    GlobalResolutions.Raw.Cochain (Δ[p] : SSet.{0}) A := by
  classical
  exact ⟨fun _ σ => if h : StrictMono σ then v ⟨OrderEmbedding.ofStrictMono σ h⟩ else 0⟩

@[simp] theorem onFaces_val [Zero A] (v : ∀ {q : ℕ}, Face p q → A) (e : Face p q) :
    (onFaces v).val q e.simplex = v e := by
  have h : StrictMono e.simplex := e.vertices.strictMono
  rw [onFaces]
  dsimp only
  rw [dite_eq_left h]
  rfl

theorem onFaces_grade [Ring A] [GlobalResolutions.Raw.Coeff A] {m : ℤ}
    (v : ∀ {q : ℕ}, Face p q → A)
    (h : ∀ (q : ℕ) (e : Face p q), v e ∈ GlobalResolutions.Raw.Coeff.grade (m - q)) :
    onFaces v ∈ GlobalResolutions.Raw.grade _ A m := by
  intro q σ
  simp only [onFaces]
  split
  · exact h _ _
  · exact AddSubgroup.zero_mem _

end Face

end GlobalResolutions.Kernel.Bar
