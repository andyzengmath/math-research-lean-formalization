module

public import HomDescent.Basic
public import Mathlib.Tactic.Abel

/-!
# Descent at a fixed level

Section 7 works in the Hom complexes of continuous graded module maps.
The projection preserves composition. Each comparison inverse acts on a
single Hom complex, and the four choices can be made independently.
-/

@[expose] public section

noncomputable section
namespace HomDescent

section Cochains

variable {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

/-- A closed degree-zero map. -/
structure ZeroCocycle (C : Cochain E) where
  val : E
  degree : val ∈ C.grade 0
  closed : C.d val = 0

/-- A degree-minus-one homotopy with specified boundary. -/
structure Primitive (C : Cochain E) (z : E) where
  val : E
  degree : val ∈ C.grade (-1)
  boundary : z = C.d val

namespace Comparison

variable {C : Cochain E} {D : Cochain F} {p : E →L[ℂ] F} (c : Comparison C D p)

def liftCycle (x : ZeroCocycle D) : ZeroCocycle C where
  val := c.inv x.val
  degree := by simpa only [add_zero] using c.inv_degree 0 x.val x.degree
  closed := by rw [c.inv_chain, x.closed, map_zero]

def projectCycle (x : ZeroCocycle C) : ZeroCocycle D where
  val := p x.val
  degree := by simpa only [add_zero] using c.proj_degree 0 x.val x.degree
  closed := by rw [c.proj_chain, x.closed, map_zero]

/-- The completed homotopy recovers the class of the given map. -/
def recover (x : ZeroCocycle D) : Primitive D (x.val - p (c.liftCycle x).val) where
  val := c.right x.val
  degree := by simpa only [zero_add] using c.right_degree 0 x.val x.degree
  boundary := by
    simpa only [x.closed, map_zero, add_zero, liftCycle] using c.right_homotopy x.val

/-- The smooth primitive is the sum of the smooth homotopy on the defect
and the lift of a completed primitive. -/
def liftPrimitive (z : ZeroCocycle C) (t : Primitive D (p z.val)) :
    Primitive C z.val where
  val := c.left z.val + c.inv t.val
  degree := (C.grade (-1)).add_mem
    (by simpa only [zero_add] using c.left_degree 0 z.val z.degree)
    (by simpa only [add_zero] using c.inv_degree (-1) t.val t.degree)
  boundary := by
    rw [map_add, c.inv_chain, ← t.boundary]
    apply sub_eq_iff_eq_add.mp
    simpa only [z.closed, map_zero, add_zero] using c.left_homotopy z.val

end Comparison
end Cochains

universe u v

/-- The total Hom spaces consist of continuous graded maps. These are the
category laws and the two cases of the graded Leibniz rule used in descent. -/
structure DGFamily (Obj : Type u) where
  Hom : Obj → Obj → Type v
  [homAdd : ∀ U V, AddCommGroup (Hom U V)]
  [homModule : ∀ U V, Module ℂ (Hom U V)]
  [homTopology : ∀ U V, TopologicalSpace (Hom U V)]
  cochain : ∀ U V, Cochain (Hom U V)
  identity : ∀ U, Hom U U
  comp : ∀ {U V W}, Hom V W →ₗ[ℂ] Hom U V →ₗ[ℂ] Hom U W
  comp_id : ∀ {U V} (f : Hom U V), comp f (identity U) = f
  id_comp : ∀ {U V} (f : Hom U V), comp (identity V) f = f
  assoc : ∀ {U V W X} (h : Hom W X) (g : Hom V W) (f : Hom U V),
    comp h (comp g f) = comp (comp h g) f
  id_degree : ∀ U, identity U ∈ (cochain U U).grade 0
  d_id : ∀ U, (cochain U U).d (identity U) = 0
  comp_degree : ∀ {U V W} {i k : ℤ} {g : Hom V W} {f : Hom U V},
    g ∈ (cochain V W).grade i → f ∈ (cochain U V).grade k →
    comp g f ∈ (cochain U W).grade (i + k)
  d_comp_zero : ∀ {U V W} {g : Hom V W}, g ∈ (cochain V W).grade 0 →
    ∀ f : Hom U V, (cochain U W).d (comp g f) =
      comp ((cochain V W).d g) f + comp g ((cochain U V).d f)
  d_comp_negOne : ∀ {U V W} {g : Hom V W}, g ∈ (cochain V W).grade (-1) →
    ∀ f : Hom U V, (cochain U W).d (comp g f) =
      comp ((cochain V W).d g) f - comp g ((cochain U V).d f)

attribute [instance] DGFamily.homAdd DGFamily.homModule DGFamily.homTopology

variable {Obj : Type*}

namespace DGFamily

variable (A : DGFamily Obj) {P R : Obj}

/-- The degree-zero cocycle measuring the failure of the composite to be the identity. -/
def defect (f : ZeroCocycle (A.cochain P R)) (g : ZeroCocycle (A.cochain R P)) :
    ZeroCocycle (A.cochain P P) where
  val := A.comp g.val f.val - A.identity P
  degree := ((A.cochain P P).grade 0).sub_mem
    (by simpa only [zero_add] using A.comp_degree g.degree f.degree) (A.id_degree P)
  closed := by
    rw [map_sub, A.d_comp_zero g.degree, g.closed, f.closed, A.d_id]
    simp only [map_zero, LinearMap.zero_apply, zero_add, sub_zero]

/-- The completed primitive after replacing both maps by homotopic representatives. -/
def changePrimitive {f f' : ZeroCocycle (A.cochain P R)}
    {g g' : ZeroCocycle (A.cochain R P)}
    (h : Primitive (A.cochain P P) (A.defect f g).val)
    (a : Primitive (A.cochain P R) (f.val - f'.val))
    (b : Primitive (A.cochain R P) (g.val - g'.val)) :
    Primitive (A.cochain P P) (A.defect f' g').val where
  val := h.val - A.comp b.val f'.val - A.comp g.val a.val
  degree := by
    apply ((A.cochain P P).grade (-1)).sub_mem
    · apply ((A.cochain P P).grade (-1)).sub_mem h.degree
      simpa only [add_zero] using A.comp_degree b.degree f'.degree
    · simpa only [zero_add] using A.comp_degree g.degree a.degree
  boundary := by
    rw [map_sub, map_sub, ← h.boundary, A.d_comp_negOne b.degree, A.d_comp_zero g.degree,
      f'.closed, g.closed, ← a.boundary, ← b.boundary]
    simp only [defect, map_zero, LinearMap.zero_apply, sub_zero, zero_add,
      map_sub, LinearMap.sub_apply]
    abel

end DGFamily

/-- A homotopy equivalence with both inverse homotopies in the given Hom spaces. -/
structure HomotopyEquiv (A : DGFamily Obj) (P R : Obj) where
  f : ZeroCocycle (A.cochain P R)
  g : ZeroCocycle (A.cochain R P)
  source : Primitive (A.cochain P P) (A.defect f g).val
  target : Primitive (A.cochain R R) (A.defect g f).val

/-- Base change on Hom spaces. The comparisons supply degree and chain
compatibility on the four ordered pairs involved in the equivalence. -/
structure HomProjection (A : DGFamily Obj) (B : DGFamily Obj) where
  proj : ∀ U V, A.Hom U V →L[ℂ] B.Hom U V
  map_id : ∀ U, proj U U (A.identity U) = B.identity U
  map_comp : ∀ {U V W} (g : A.Hom V W) (f : A.Hom U V),
    proj U W (A.comp g f) = B.comp (proj V W g) (proj U V f)

variable {A : DGFamily Obj} {B : DGFamily Obj} (p : HomProjection A B) {P R : Obj}

namespace HomProjection

/-- The single-Hom comparison required from the analytic construction. -/
abbrev Compares (U V : Obj) :=
  Comparison (A.cochain U V) (B.cochain U V) (p.proj U V)

/-- Form the completed primitive, then lift it along the comparison on endomorphisms. -/
def descendHomotopy (pr : p.Compares P R) (rp : p.Compares R P) (pp : p.Compares P P)
    (f : ZeroCocycle (B.cochain P R)) (g : ZeroCocycle (B.cochain R P))
    (h : Primitive (B.cochain P P) (B.defect f g).val) :
    Primitive (A.cochain P P) (A.defect (pr.liftCycle f) (rp.liftCycle g)).val := by
  let t := B.changePrimitive (f := f) (g := g) (f' := pr.projectCycle (pr.liftCycle f))
    (g' := rp.projectCycle (rp.liftCycle g)) h (pr.recover f) (rp.recover g)
  refine pp.liftPrimitive (A.defect (pr.liftCycle f) (rp.liftCycle g)) ⟨t.val, t.degree, ?_⟩
  rw [← t.boundary]
  simp only [DGFamily.defect, Comparison.projectCycle, map_sub, p.map_comp, p.map_id]

/-- Apply the primitive construction at both ends of the same equivalence. -/
def descend (pr : p.Compares P R) (rp : p.Compares R P)
    (pp : p.Compares P P) (rr : p.Compares R R) (e : HomotopyEquiv B P R) :
    HomotopyEquiv A P R where
  f := pr.liftCycle e.f
  g := rp.liftCycle e.g
  source := p.descendHomotopy pr rp pp e.f e.g e.source
  target := p.descendHomotopy rp pr rr e.g e.f e.target

end HomProjection

/-- Same-level descent with explicit recovery of both supplied homotopy classes. -/
theorem sameLevelDescent (pr : p.Compares P R) (rp : p.Compares R P)
    (pp : p.Compares P P) (rr : p.Compares R R) (e : HomotopyEquiv B P R) :
    ∃ l : HomotopyEquiv A P R,
      l.f.val = pr.inv e.f.val ∧ l.g.val = rp.inv e.g.val ∧
      pr.right e.f.val ∈ (B.cochain P R).grade (-1) ∧
      rp.right e.g.val ∈ (B.cochain R P).grade (-1) ∧
      e.f.val - p.proj P R l.f.val = (B.cochain P R).d (pr.right e.f.val) ∧
      e.g.val - p.proj R P l.g.val = (B.cochain R P).d (rp.right e.g.val) :=
  ⟨p.descend pr rp pp rr e, rfl, rfl, (pr.recover e.f).degree, (rp.recover e.g).degree,
    (pr.recover e.f).boundary, (rp.recover e.g).boundary⟩

end HomDescent
