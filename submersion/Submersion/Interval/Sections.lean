module

public import Submersion.Interval.Frames

/-!
# Ordinary rings of smooth functions on open sets

An element is an actual function on U. Smoothness is witnessed by a function
of the ambient variable, with values outside U unrestricted. This permits the
zero ring when the parameter set is empty.
-/

@[expose] public section

noncomputable section

open Set Function
open scoped ContDiff

namespace Submersion.Interval

variable {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

def sectionRing (U : Set E) : Subring (U → ℝ) where
  carrier := {g | ∃ f : E → ℝ, ContDiffOn ℝ ∞ f U ∧ U.domRestrict f = g}
  zero_mem' := ⟨fun _ ↦ 0, contDiffOn_const, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, contDiffOn_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.add hg, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨_, hf.neg, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨_, hf.mul hg, rfl⟩

abbrev Sections (U : Set E) := ↥(sectionRing U)

variable {U : Set E} {Y : Set P}

def sectionOf (U : Set E) (f : E → ℝ) (sf : ContDiffOn ℝ ∞ f U) : Sections U :=
  ⟨U.domRestrict f, f, sf, rfl⟩

theorem representative (g : Sections U) :
    ∃ f : E → ℝ, ∃ sf : ContDiffOn ℝ ∞ f U, sectionOf U f sf = g := by
  obtain ⟨f, sf, h⟩ := g.2
  exact ⟨f, sf, Subtype.ext h⟩

def ev (u : U) : Sections U →+* ℝ :=
  (Pi.evalRingHom (fun _ : U ↦ ℝ) u).comp (sectionRing U).subtype

@[simp]
theorem ev_section (u : U) (f : E → ℝ) (s : ContDiffOn ℝ ∞ f U) :
    ev u (sectionOf U f s) = f u := rfl

theorem section_ext {f g : Sections U} (h : ∀ x : U, ev x f = ev x g) : f = g :=
  Subtype.ext (funext h)

/-- Pullback along the first projection, with both domain restrictions explicit. -/
def productPull (U : Set E) (Y : Set P) : Sections U →+* Sections (U ×ˢ Y) where
  toFun g := ⟨fun z ↦ g.1 ⟨z.1.1, z.2.1⟩, by
    obtain ⟨f, sf, rfl⟩ := representative g
    exact ⟨f ∘ Prod.fst, sf.comp contDiffOn_fst (fun _ hz ↦ hz.1), rfl⟩⟩
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_add' _ _ := rfl

@[simp]
theorem ev_pull (z : ↥(U ×ˢ Y)) (g : Sections U) :
    ev z (productPull U Y g) = ev ⟨z.val.1, z.property.1⟩ g := rfl

/-- Empty parameters give a flat zero target for every base. -/
theorem empty_flat (U : Set E) : (productPull U (∅ : Set P)).Flat := by
  rw [flat_iff_factors]
  intro q a b _
  refine ⟨0, fun _ j ↦ j.elim0, fun j ↦ j.elim0, fun _ ↦ section_ext ?_, fun j ↦ j.elim0⟩
  intro z
  exact (notMem_empty _ z.2.2).elim

/-- With a singleton parameter space, evaluation at its unique point in Y
is inverse to pullback. -/
theorem one_parameter_flat [Subsingleton P] (U : Set E) (Y : Set P) :
    (productPull U Y).Flat := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact empty_flat U
  apply RingHom.Flat.of_bijective
  constructor
  · intro f g e
    apply section_ext
    intro x
    exact congrArg (ev (U := U ×ˢ Y) ⟨(x,y), x.2, hy⟩) e
  · intro b
    obtain ⟨f, sf, rfl⟩ := representative b
    have h : ContDiffOn ℝ ∞ (fun x ↦ f (x,y)) U :=
      sf.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ ⟨hx, hy⟩)
    refine ⟨sectionOf U _ h, section_ext ?_⟩
    intro z
    change f (z.val.1, y) = f z.val
    rw [Subsingleton.elim y z.val.2]

variable {I : Set ℝ} {q : ℕ}

/-- Evaluation transfers a relation of sections to a pointwise relation.
The same chosen frame gives the finite algebraic presentation. -/
theorem factor_from_frame {a : Fin q → ℝ → ℝ} {b : Fin q → ℝ × P → ℝ}
    (sa : ∀ i, ContDiffOn ℝ ∞ (a i) I) (sb : ∀ i, ContDiffOn ℝ ∞ (b i) (I ×ˢ Y))
    {n : ℕ} (frame : Frame I Y (fun _ : Fin 1 ↦ a) b n) :
    Factors (productPull I Y) (fun i ↦ sectionOf I _ (sa i))
      (fun i ↦ sectionOf (I ×ˢ Y) _ (sb i)) := by
  obtain ⟨c, h, sc, sh, zero, eq⟩ := frame
  refine ⟨n, fun i j ↦ sectionOf I _ (sc i j), fun j ↦ sectionOf (I ×ˢ Y) _ (sh j), ?_, ?_⟩
  · intro i
    apply section_ext
    intro z
    simpa only [map_sum, map_mul, ev_pull, ev_section] using eq z z.2 i
  · intro j
    apply section_ext
    intro x
    simpa only [map_sum, map_mul, ev_section, map_zero] using zero x x.2 0 j

/-- Global part of Theorem 1 from the global part of Theorem 2. -/
theorem RelationLifting.flat (lift : RelationLifting P) (ne : I.Nonempty) (op : IsOpen I)
    (connected : OrdConnected I) (yo : IsOpen Y) : (productPull I Y).Flat := by
  rw [flat_iff_factors]
  intro q a b rel
  choose u su hu using fun i ↦ representative (a i)
  choose v sv hv using fun i ↦ representative (b i)
  have input : Relation I Y (fun _ : Fin 1 ↦ u) v := by
    refine ⟨fun _ ↦ su, sv, ?_⟩
    intro z hz _
    have r := congrArg (ev (U := I ×ˢ Y) ⟨z,hz⟩) rel
    simp only [map_sum, map_mul, map_zero, ← hu, ← hv, ev_pull, ev_section] at r
    exact r
  have frame := (lift I Y ne op connected yo _ _ input).1
  simpa only [hu, hv] using factor_from_frame su sv frame

end Submersion.Interval
