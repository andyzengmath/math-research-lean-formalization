module

public import HomDescent.CurvedHom
public import HomDescent.Application

/-!
# Descent for represented Hom complexes

The coordinate identifications relate the total cochains of the operator
presentation to continuous graded module maps. In these coordinates the
projection on actual maps is induced by the given Hom projection.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {K : Type*} [Ring K] [Algebra ℂ K] [TopologicalSpace K]
  {D : Curved.Coefficients K}

namespace Curved

variable {M N : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup N] [Module ℂ N] [TopologicalSpace N]
  [IsTopologicalAddGroup N] [ContinuousConstSMul ℂ N]
  (X : Connection D M) (Y : Connection D N)

theorem Connection.homD_zero (f : M →L[ℂ] N) :
    X.homD Y 0 f = Y.d.comp f - f.comp X.d := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [Connection.homD_apply, zpow_zero, one_smul, sub_apply, ContinuousLinearMap.comp_apply]

theorem Connection.homD_negOne (h : M →L[ℂ] N) :
    X.homD Y (-1) h = Y.d.comp h + h.comp X.d := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [Connection.homD_apply, zpow_neg_one, inv_neg_one, neg_one_smul,
    sub_neg_eq_add, add_apply, ContinuousLinearMap.comp_apply]

/-- The four actual continuous operators and the equations of a module equivalence. -/
structure ModuleHomotopyEquiv where
  f : X.hom Y 0
  g : Y.hom X 0
  source : X.hom X (-1)
  target : Y.hom Y (-1)
  f_closed : Y.d.comp f.val = f.val.comp X.d
  g_closed : X.d.comp g.val = g.val.comp Y.d
  source_eq : g.val.comp f.val - ContinuousLinearMap.id ℂ M =
    X.d.comp source.val + source.val.comp X.d
  target_eq : f.val.comp g.val - ContinuousLinearMap.id ℂ N =
    Y.d.comp target.val + target.val.comp Y.d

/-- The projected representative is closed and differs from the given one by a homotopy. -/
structure Recovers (initial projected : M →L[ℂ] N) : Prop where
  degree : projected ∈ X.hom Y 0
  closed : Y.d.comp projected = projected.comp X.d
  homotopy : ∃ a : X.hom Y (-1), initial - projected = Y.d.comp a.val + a.val.comp X.d

end Curved

variable {Obj : Type*} {A B : DGFamily Obj} {P R : Obj}

/-- Evaluation of the total Hom coordinates on curved modules. Only homogeneous
inputs are required to intertwine the total and signed differentials. -/
structure HomRealization (A : DGFamily Obj) (D : Curved.Coefficients K) where
  Space : Obj → Type*
  [add : ∀ U, AddCommGroup (Space U)]
  [scalar : ∀ U, Module ℂ (Space U)]
  [topology : ∀ U, TopologicalSpace (Space U)]
  [topAdd : ∀ U, IsTopologicalAddGroup (Space U)]
  [topScalar : ∀ U, ContinuousConstSMul ℂ (Space U)]
  conn : ∀ U, Curved.Connection D (Space U)
  curved : ∀ U, (conn U).IsCurved
  eval : ∀ U V, A.Hom U V →ₗ[ℂ] (Space U →L[ℂ] Space V)
  eval_degree : ∀ {U V i} {x : A.Hom U V}, x ∈ (A.cochain U V).grade i →
    eval U V x ∈ (conn U).hom (conn V) i
  eval_id : ∀ U, eval U U (A.identity U) = ContinuousLinearMap.id ℂ (Space U)
  eval_comp : ∀ {U V W} (g : A.Hom V W) (f : A.Hom U V),
    eval U W (A.comp g f) = (eval V W g).comp (eval U V f)
  eval_d : ∀ {U V i} {x : A.Hom U V}, x ∈ (A.cochain U V).grade i →
    eval U V ((A.cochain U V).d x) = (conn U).homD (conn V) i (eval U V x)

attribute [instance] HomRealization.add HomRealization.scalar HomRealization.topology
  HomRealization.topAdd HomRealization.topScalar

namespace HomRealization

variable (S : HomRealization A D)

theorem eval_closed (f : ZeroCocycle (A.cochain P R)) :
    (S.conn R).d.comp (S.eval P R f.val) = (S.eval P R f.val).comp (S.conn P).d := by
  have h := S.eval_d f.degree
  rw [f.closed, map_zero, Curved.Connection.homD_zero] at h
  exact sub_eq_zero.mp h.symm

theorem eval_boundary {z : A.Hom P R} (a : Primitive (A.cochain P R) z) :
    S.eval P R z = (S.conn R).d.comp (S.eval P R a.val) +
      (S.eval P R a.val).comp (S.conn P).d := by
  refine (congrArg (S.eval P R) a.boundary).trans ?_
  rw [S.eval_d a.degree, Curved.Connection.homD_negOne]

theorem eval_defect (f : ZeroCocycle (A.cochain P R)) (g : ZeroCocycle (A.cochain R P)) :
    S.eval P P (A.defect f g).val =
      (S.eval R P g.val).comp (S.eval P R f.val) - ContinuousLinearMap.id ℂ (S.Space P) := by
  change S.eval P P (A.comp g.val f.val - A.identity P) = _
  rw [map_sub, S.eval_comp, S.eval_id]

/-- Evaluate both inverse maps and both primitives of an abstract equivalence. -/
def realize (e : HomotopyEquiv A P R) :
    Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R) where
  f := ⟨S.eval P R e.f.val, S.eval_degree e.f.degree⟩
  g := ⟨S.eval R P e.g.val, S.eval_degree e.g.degree⟩
  source := ⟨S.eval P P e.source.val, S.eval_degree e.source.degree⟩
  target := ⟨S.eval R R e.target.val, S.eval_degree e.target.degree⟩
  f_closed := S.eval_closed e.f
  g_closed := S.eval_closed e.g
  source_eq := (S.eval_defect e.f e.g).symm.trans (S.eval_boundary e.source)
  target_eq := (S.eval_defect e.g e.f).symm.trans (S.eval_boundary e.target)

/-- Restrict evaluation to a single degree. -/
def onDegree (U V : Obj) (i : ℤ) :
    (A.cochain U V).grade i →ₗ[ℂ] (S.conn U).hom (S.conn V) i :=
  LinearMap.codRestrict ((S.conn U).hom (S.conn V) i)
    ((S.eval U V).domRestrict ((A.cochain U V).grade i)) fun x ↦ S.eval_degree x.property

/-- The full coordinate identification hypothesis, degree by degree. -/
def Identifies : Prop := ∀ U V i, Function.Bijective (S.onDegree U V i)

variable (h : S.Identifies)

def coordinates (U V : Obj) (i : ℤ) :
    (A.cochain U V).grade i ≃ₗ[ℂ] (S.conn U).hom (S.conn V) i :=
  LinearEquiv.ofBijective (S.onDegree U V i) (h U V i)

def encode {i : ℤ} (f : (S.conn P).hom (S.conn R) i) : (A.cochain P R).grade i :=
  (S.coordinates h P R i).symm f

theorem eval_encode {i : ℤ} (f : (S.conn P).hom (S.conn R) i) :
    S.eval P R (S.encode h f).val = f.val :=
  congrArg Subtype.val ((S.coordinates h P R i).apply_symm_apply f)

theorem encode_eval {i : ℤ} {x : A.Hom P R} (hx : x ∈ (A.cochain P R).grade i) :
    (S.encode h (P := P) (R := R) (i := i) ⟨S.eval P R x, S.eval_degree hx⟩).val = x :=
  congrArg Subtype.val ((S.coordinates h P R i).symm_apply_apply ⟨x, hx⟩)

include h in
theorem grade_ext {i : ℤ} {x y : A.Hom P R}
    (hx : x ∈ (A.cochain P R).grade i) (hy : y ∈ (A.cochain P R).grade i)
    (he : S.eval P R x = S.eval P R y) : x = y := by
  have hxy : (⟨x, hx⟩ : (A.cochain P R).grade i) = ⟨y, hy⟩ :=
    (h P R i).1 (Subtype.ext he)
  exact congrArg Subtype.val hxy

/-- Closedness in coordinates follows by injectivity in degree one. -/
def encodeCycle (f : (S.conn P).hom (S.conn R) 0)
    (hf : (S.conn R).d.comp f.val = f.val.comp (S.conn P).d) :
    ZeroCocycle (A.cochain P R) where
  val := (S.encode h f).val
  degree := (S.encode h f).property
  closed := by
    apply S.grade_ext h ((A.cochain P R).d_grade 0 _ (S.encode h f).property)
      (Submodule.zero_mem _)
    rw [S.eval_d (S.encode h f).property, S.eval_encode, Curved.Connection.homD_zero,
      hf, sub_self, map_zero]

def encodePrimitive (f : ZeroCocycle (A.cochain P R)) (g : ZeroCocycle (A.cochain R P))
    (a : (S.conn P).hom (S.conn P) (-1))
    (ha : (S.eval R P g.val).comp (S.eval P R f.val) - ContinuousLinearMap.id ℂ (S.Space P) =
      (S.conn P).d.comp a.val + a.val.comp (S.conn P).d) :
    Primitive (A.cochain P P) (A.defect f g).val where
  val := (S.encode h a).val
  degree := (S.encode h a).property
  boundary := by
    apply S.grade_ext h (A.defect f g).degree
      ((A.cochain P P).d_grade (-1) _ (S.encode h a).property)
    rw [S.eval_defect, S.eval_d (S.encode h a).property, S.eval_encode,
      Curved.Connection.homD_negOne]
    exact ha

/-- Bring a supplied equivalence of continuous module maps into the total Hom complexes. -/
def encodeEquiv (e : Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R)) :
    HomotopyEquiv A P R := by
  let f := S.encodeCycle h e.f e.f_closed
  let g := S.encodeCycle h e.g e.g_closed
  have hf : S.eval P R f.val = e.f.val := S.eval_encode h e.f
  have hg : S.eval R P g.val = e.g.val := S.eval_encode h e.g
  refine ⟨f, g, S.encodePrimitive h f g e.source ?_, S.encodePrimitive h g f e.target ?_⟩
  · rw [hf, hg]
    exact e.source_eq
  · rw [hf, hg]
    exact e.target_eq

end HomRealization

variable {K' : Type*} [Ring K'] [Algebra ℂ K'] [TopologicalSpace K']
  {D' : Curved.Coefficients K'} (q : HomProjection A B)
  (S : HomRealization A D) (L : HomRealization B D') (hs : S.Identifies) (hl : L.Identifies)

/-- Projection on actual maps, using the smooth coordinates and completed evaluation. -/
def HomProjection.projectOperator (U V : Obj) (f : (S.conn U).hom (S.conn V) 0) :
    L.Space U →L[ℂ] L.Space V :=
  L.eval U V (q.proj U V (S.encode hs f).val)

theorem HomProjection.recoverOperator (c : q.Compares P R)
    (f : (L.conn P).hom (L.conn R) 0) (x : ZeroCocycle (A.cochain P R))
    (a : Primitive (B.cochain P R) ((L.encode hl f).val - q.proj P R x.val)) :
    Curved.Recovers (L.conn P) (L.conn R) f.val
      (q.projectOperator S L hs P R ⟨S.eval P R x.val, S.eval_degree x.degree⟩) := by
  unfold HomProjection.projectOperator
  rw [S.encode_eval hs x.degree]
  refine ⟨L.eval_degree (c.projectCycle x).degree, L.eval_closed (c.projectCycle x),
    ⟨⟨L.eval P R a.val, L.eval_degree a.degree⟩, ?_⟩⟩
  have h := L.eval_boundary a
  rw [map_sub, L.eval_encode] at h
  exact h

include hl in
/-- Same-level descent for represented Hom complexes. The input and output
equivalences consist of actual continuous operators between the curved modules.
The two recovery equations use the projection induced by these coordinates. -/
theorem representedDescent {b N j : ℕ}
    (pr : Presentation b N j (A.cochain P R) (B.cochain P R) (q.proj P R))
    (rp : Presentation b N j (A.cochain R P) (B.cochain R P) (q.proj R P))
    (pp : Presentation b N j (A.cochain P P) (B.cochain P P) (q.proj P P))
    (rr : Presentation b N j (A.cochain R R) (B.cochain R R) (q.proj R R))
    (e : Curved.ModuleHomotopyEquiv (L.conn P) (L.conn R)) :
    ∃ l : Curved.ModuleHomotopyEquiv (S.conn P) (S.conn R),
      Curved.Recovers (L.conn P) (L.conn R) e.f.val (q.projectOperator S L hs P R l.f) ∧
      Curved.Recovers (L.conn R) (L.conn P) e.g.val (q.projectOperator S L hs R P l.g) := by
  obtain ⟨l, ⟨a⟩, ⟨b'⟩⟩ := presentedDescent q pr rp pp rr (L.encodeEquiv hl e)
  exact ⟨S.realize l, q.recoverOperator S L hs hl pr.compare e.f l.f a,
    q.recoverOperator S L hs hl rp.compare e.g l.g b'⟩

end HomDescent
