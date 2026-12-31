module

public import GlobalResolutions.BarSimplexCollapse

@[expose] public section

/-!
# Pullback in every ordinary form degree

The natural-number extension keeps the degree fixed while simplex
dimensions vary. In a composite passing through a lower dimension,
alternation already forces each omitted component to be zero.
-/

open CategoryTheory Set
open scoped ContDiff Simplicial

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {p q r a : ℕ} {E A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The missing degrees are zero in the full alternating space. -/
theorem form_above (g : Form E A p a) (h : p < a) : g = 0 := by
  funext y
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply (Pi.basisFun ℝ (Fin p)).ext_alternating
  intro v hv
  exact (not_le.mpr h (by simpa using Fintype.card_le_of_injective v hv)).elim

/-- Extend a list of forms by zero in degrees above the simplex dimension. -/
def formComponent (f : Forms E A p) (a : ℕ) : Form E A p a :=
  if h : a < p + 1 then f ⟨a, h⟩ else 0

@[simp] theorem formComponent_val (f : Forms E A p) (a : Fin (p + 1)) :
    formComponent f a.val = f a := dite_eq_left a.isLt

/-- It suffices to check a proposed component in the dimensions where it can be nonzero. -/
theorem formComponent_eq (f : Forms E A p) (g : Form E A p a)
    (h : ∀ ha : a < p + 1, f ⟨a, ha⟩ = g) : formComponent f a = g := by
  by_cases ha : a < p + 1
  · exact (dite_eq_left ha).trans (h ha)
  · rw [formComponent, dite_eq_right ha, form_above g (by omega)]

namespace SimplexMap

variable (σ : SimplexMap p q)

/-- Pullback of one alternating field, retaining its original form degree. -/
def pullForm (f : Form E A p a) : Form E A q a :=
  fun y => (f (y.1, σ.map y.2)).compContinuousLinearMap σ.linear

theorem pullForm_comp (τ : SimplexMap q r) (f : Form E A p a) :
    (σ.comp τ).pullForm f = τ.pullForm (σ.pullForm f) := by
  funext y
  simp only [pullForm, map_comp, linear_comp]
  rfl

@[simp] theorem pullForm_face (e : Face p q) (f : Form E A p a) :
    pullForm e.simplex f = e.pullForm f := by
  funext y
  rw [pullForm, map_face, linear_face]
  rfl

/-- All components over the new simplex, including its zero-form. -/
def pull (f : Forms E A p) : Forms E A q :=
  fun b => σ.pullForm (formComponent f b.val)

theorem pull_apply (f : Forms E A p) (b : Fin (q + 1)) (u : E) (x : Times q)
    (v : Fin b.val → Times q) :
    σ.pull f b (u, x) v =
      formComponent f b.val (u, σ.map x) (fun j => σ.linear (v j)) := rfl

theorem formComponent_pull (f : Forms E A p) (a : ℕ) :
    formComponent (σ.pull f) a = σ.pullForm (formComponent f a) :=
  formComponent_eq _ _ fun _ => rfl

theorem pull_comp (τ : SimplexMap q r) (f : Forms E A p) :
    (σ.comp τ).pull f = τ.pull (σ.pull f) := by
  funext b
  rw [pull, pull, pullForm_comp, formComponent_pull]

@[simp] theorem pull_face (e : Face p q) (f : Forms E A p) :
    pull e.simplex f = e.pull f := by
  funext b
  rw [pull, pullForm_face, formComponent, dite_eq_left (b.isLt.trans_le (Nat.succ_le_succ e.dim_le))]
  rfl

@[simp] theorem pull_top (f : Forms E A p) : pull (Face.top p) f = f := by
  rw [Face.top, pull_face, Face.pull_whole]

theorem pull_zero (f : Forms E A p) (u : E) (x : Times q) :
    σ.pull f 0 (u, x) ![] = f 0 (u, σ.map x) ![] := by
  change σ.pullForm (formComponent f 0) (u, x) ![] = _
  rw [formComponent, dite_eq_left (Nat.succ_pos p)]
  exact congrArg (fun v => f 0 (u, σ.map x) v)
    (Subsingleton.elim (σ.linear ∘ (![] : Fin 0 → Times q)) ![])

theorem pull_vertex (f : Forms E A p) (u : E) (j : Fin (q + 1)) :
    σ.pull f 0 (u, vertex j) ![] = f 0 (u, vertex (σ j)) ![] := by
  rw [pull_zero, map_vertex]

/-- A surjection on vertices admits a face section simultaneously for all forms. -/
theorem exists_pull_section (h : Function.Surjective σ) :
    ∃ e : Face q p, ∀ f : Forms E A p, e.pull (σ.pull f) = f := by
  obtain ⟨g, hg⟩ := h.hasRightInverse
  have hm : StrictMono g := by
    intro i j hij
    apply (SSet.stdSimplex.monotone_apply σ).reflect_lt
    exact (hg i).trans_lt (hij.trans_eq (hg j).symm)
  let e : Face q p := ⟨OrderEmbedding.ofStrictMono g hm⟩
  have he : σ.comp e.simplex = Face.top p := SSet.stdSimplex.ext _ _ hg
  exact ⟨e, fun f => by rw [← pull_face, ← pull_comp, he, pull_top]⟩

theorem pull_injective (h : Function.Surjective σ) :
    Function.Injective (σ.pull (E := E) (A := A)) := by
  obtain ⟨e, he⟩ := σ.exists_pull_section (E := E) (A := A) h
  exact Function.LeftInverse.injective (g := e.pull) he

end SimplexMap

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

theorem SmoothForms.formComponent {f : Forms E A p} (hf : SmoothForms P f) (a : ℕ) :
    SmoothForm P (Bar.formComponent f a) := by
  unfold Bar.formComponent
  split
  · exact hf _
  · exact smoothForm_zero

/-- Pull the ambient smooth witness back on its open inverse image. -/
theorem SmoothForm.pullSimplex {f : Form E A p a} (hf : SmoothForm P f) (σ : SimplexMap p q) :
    SmoothForm P (σ.pullForm f) := by
  let φ := fun y : E × Times q => (y.1, σ.map y.2)
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.prodMk (σ.contDiff.comp contDiff_snd)
  have hmap : MapsTo φ (P ×ˢ ordered q) (P ×ˢ ordered p) :=
    fun _ hy => ⟨hy.1, σ.mapsTo_ordered hy.2⟩
  intro y hy
  obtain ⟨U, g, hU, hyU, hg, he⟩ := hf _ (hmap hy)
  refine ⟨φ ⁻¹' U, σ.pullForm g, hU.preimage hφ.continuous, hyU, ?_, ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM σ.linear).contDiff.comp_contDiffOn
      (hg.comp (s := φ ⁻¹' U) hφ.contDiffOn fun _ h => h)
  · intro z hz
    exact congrArg (fun L => L.compContinuousLinearMap σ.linear) (he ⟨hmap hz.1, hz.2⟩)

theorem SmoothForms.pullSimplex {f : Forms E A p} (hf : SmoothForms P f) (σ : SimplexMap p q) :
    SmoothForms P (σ.pull f) := fun _ => (hf.formComponent _).pullSimplex σ

end GlobalResolutions.Kernel.Bar
