module

public import Resolution.Basic
public import Resolution.Monics.SeriesSum
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Germs of real analytic functions

`AnalyticGerm p` is the ring of germs at a point `p` of a normed space of real functions that are
analytic near `p`. It is a subring of the ring of all germs of real functions at `p`, and it is
contained in the ring `SmoothGerm p` of smooth germs (`analyticGerms_le_smoothGerms`). The
composition with an analytic map is a homomorphism of rings of analytic germs (`analyticGermComp`).

`analyticGermEquiv σ` is the isomorphism of the ring `convergentSeries σ` of convergent real power
series in finitely many variables `σ` with the ring of germs of analytic functions at the origin of
`σ → ℝ`. It sends a power series to the germ of its sum. A basis of a finite-dimensional space gives
the corresponding isomorphism at every point of this space (`analyticGermEquivOfBasis`).
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Resolution

/-! ### The ring of germs -/

section Germs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {p : X}

/-- The germs at `p` of real functions that are analytic near `p`, as a subring of all germs. Here
`AnalyticAt ℝ f p` says that `f` is the sum of a convergent power series on a ball with the centre
`p`, and then `f` is analytic at all points of this ball. -/
def analyticGerms (p : X) : Subring (Germ (𝓝 p) ℝ) where
  carrier := {g | ∃ f : X → ℝ, AnalyticAt ℝ f p ∧ (f : Germ (𝓝 p) ℝ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun x ↦ f x * g x, hf.mul hg, rfl⟩
  one_mem' := ⟨fun _ ↦ 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨fun x ↦ f x + g x, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ ↦ 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨fun x ↦ -f x, hf.neg, rfl⟩

/-- The stalk at `p` of the sheaf of real analytic functions. -/
abbrev AnalyticGerm (p : X) : Type _ := analyticGerms p

/-- The germ of a function analytic near `p`. -/
def analyticGermAt {f : X → ℝ} (h : AnalyticAt ℝ f p) : AnalyticGerm p :=
  ⟨(f : Germ (𝓝 p) ℝ), f, h, rfl⟩

theorem analyticGermAt_eq_iff {f g : X → ℝ} {hf : AnalyticAt ℝ f p} {hg : AnalyticAt ℝ g p} :
    analyticGermAt hf = analyticGermAt hg ↔ f =ᶠ[𝓝 p] g :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem exists_analyticGermAt (g : AnalyticGerm p) :
    ∃ (f : X → ℝ) (h : AnalyticAt ℝ f p), analyticGermAt h = g := by
  obtain ⟨_, f, h, rfl⟩ := g
  exact ⟨f, h, rfl⟩

/-- The real numbers act on analytic germs as constant functions. -/
instance : Algebra ℝ (AnalyticGerm p) :=
  RingHom.toAlgebra
    { toFun r := analyticGermAt (f := fun _ ↦ r) analyticAt_const
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- A sum of germs of analytic functions is the germ of the sum. -/
theorem sum_analyticGermAt {ι : Type*} {f : ι → X → ℝ} (hf : ∀ i, AnalyticAt ℝ (f i) p)
    (s : Finset ι) : ∑ i ∈ s, analyticGermAt (hf i) =
      analyticGermAt (Finset.analyticAt_fun_sum s fun i _ ↦ hf i) := by
  refine Subtype.ext ((map_sum (analyticGerms p).subtype _ _).trans ?_)
  exact (map_sum (Germ.coeAddHom (𝓝 p)) f s).symm.trans (congrArg _ (Finset.sum_fn _ _))

/-- The composition of the analytic germs at `p'` with a map `q` that is analytic near `p` and
sends `p` to `p'`. -/
def analyticGermComp {q : X → Y} {p' : Y} (hq : AnalyticAt ℝ q p) (e : q p = p') :
    AnalyticGerm p' →ₐ[ℝ] AnalyticGerm p where
  toFun g := ⟨g.1.compTendsto q (e ▸ hq.continuousAt), by
    obtain ⟨_, f, hf, rfl⟩ := g
    exact ⟨fun x ↦ f (q x), (e ▸ hf : AnalyticAt ℝ f (q p)).comp hq, rfl⟩⟩
  map_one' := rfl
  map_mul' g h := by
    obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
    rfl
  map_zero' := rfl
  map_add' g h := by
    obtain ⟨⟨_, f, hf, rfl⟩, ⟨_, k, hk, rfl⟩⟩ := g, h
    rfl
  commutes' _ := rfl

end Germs

/-- A function that is analytic at a point is smooth near this point. -/
theorem SmoothNear.of_analyticAt {X F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : X → F} {p : X}
    (h : AnalyticAt ℝ f p) : SmoothNear f p :=
  h.eventually_analyticAt.mono fun _ hx ↦ hx.contDiffAt

/-- Germs of analytic functions are germs of smooth functions. -/
theorem analyticGerms_le_smoothGerms {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : X) :
    analyticGerms p ≤ smoothGerms p := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, .of_analyticAt hf, rfl⟩

/-! ### Convergent power series as germs -/

section Equivalence

/-- The homomorphism that sends a convergent power series to the germ of its sum. -/
def seriesGerm (σ : Type*) [Fintype σ] : convergentSeries σ →ₐ[ℝ] AnalyticGerm (0 : σ → ℝ) where
  toFun F := analyticGermAt (analyticAt_seriesSum F.2)
  map_one' := (analyticGermAt_eq_iff (hg := analyticAt_const)).mpr <|
    .of_forall fun x ↦ seriesSum_algebraMap 1 x
  map_mul' F G := by
    refine (analyticGermAt_eq_iff
      (hg := (analyticAt_seriesSum F.2).mul (analyticAt_seriesSum G.2))).mpr ?_
    filter_upwards [eventually_summable_seriesSum F.2, eventually_summable_seriesSum G.2]
      with x hF hG using seriesSum_mul hF hG
  map_zero' := (analyticGermAt_eq_iff (hg := analyticAt_const)).mpr <|
    .of_forall fun x ↦ by simp [seriesSum]
  map_add' F G := by
    refine (analyticGermAt_eq_iff
      (hg := (analyticAt_seriesSum F.2).add (analyticAt_seriesSum G.2))).mpr ?_
    filter_upwards [eventually_summable_seriesSum F.2, eventually_summable_seriesSum G.2]
      with x hF hG using seriesSum_add hF hG
  commutes' c := (analyticGermAt_eq_iff (hg := analyticAt_const)).mpr <|
    .of_forall fun x ↦ seriesSum_algebraMap c x

variable {σ : Type*} [Fintype σ]

theorem seriesGerm_bijective : Function.Bijective (seriesGerm σ) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun F zero ↦ Subtype.ext ?_
    exact eq_zero_of_seriesSum_eventuallyEq F.2
      ((analyticGermAt_eq_iff (hf := analyticAt_seriesSum F.2) (hg := analyticAt_const)).mp zero)
  · intro g
    obtain ⟨f, hf, rfl⟩ := exists_analyticGermAt g
    obtain ⟨F, hF, eq⟩ := exists_seriesSum_eventuallyEq hf
    exact ⟨⟨F, hF⟩, (analyticGermAt_eq_iff (hf := analyticAt_seriesSum hF)).mpr eq⟩

/-- **Convergent power series are germs of analytic functions.** The ring of convergent real power
series in finitely many variables is isomorphic to the ring of germs at the origin of real analytic
functions. A series `F` is sent to the germ of its sum `x ↦ ∑ F_k x ^ k`. -/
def analyticGermEquiv (σ : Type*) [Fintype σ] :
    convergentSeries σ ≃ₐ[ℝ] AnalyticGerm (0 : σ → ℝ) :=
  AlgEquiv.ofBijective (seriesGerm σ) seriesGerm_bijective

/-- The isomorphism sends a convergent power series to the germ of its sum. -/
theorem analyticGermEquiv_apply (F : convergentSeries σ) :
    analyticGermEquiv σ F = analyticGermAt (analyticAt_seriesSum F.2) :=
  AlgEquiv.ofBijective_apply _ _ _

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The sum of a convergent power series in the coordinates of a basis with the origin `p` is
analytic near `p`. -/
theorem analyticAt_seriesSum_repr (b : Module.Basis σ ℝ X) (p : X) {F : MvPowerSeries σ ℝ}
    (hF : F ∈ convergentSeries σ) : AnalyticAt ℝ (fun x ↦ seriesSum F (b.repr (x - p))) p := by
  have coordinates : AnalyticAt ℝ (fun x ↦ b.equivFunL (x - p)) p :=
    (b.equivFunL.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  refine AnalyticAt.comp (g := seriesSum F) ?_ coordinates
  simpa using analyticAt_seriesSum hF

/-- The isomorphism between the ring of convergent power series and the ring of germs at `p` of
analytic functions that is given by a basis `b` of the space. A series `F` is sent to the germ of
the sum of `F` at the coordinates of `x - p` with respect to `b`. -/
def analyticGermEquivOfBasis (b : Module.Basis σ ℝ X) (p : X) :
    convergentSeries σ ≃ₐ[ℝ] AnalyticGerm p :=
  (analyticGermEquiv σ).trans <| AlgEquiv.ofAlgHom
    (analyticGermComp (q := fun x ↦ b.equivFunL (x - p))
      ((b.equivFunL.analyticAt _).comp (analyticAt_id.sub analyticAt_const)) (by simp))
    (analyticGermComp (q := fun z ↦ b.equivFunL.symm z + p)
      ((b.equivFunL.symm.analyticAt _).add analyticAt_const) (by simp))
    (AlgHom.ext fun g ↦ by
      obtain ⟨f, hf, rfl⟩ := exists_analyticGermAt g
      refine Subtype.ext (Germ.coe_eq.mpr (.of_forall fun x ↦ ?_))
      simp)
    (AlgHom.ext fun g ↦ by
      obtain ⟨f, hf, rfl⟩ := exists_analyticGermAt g
      refine Subtype.ext (Germ.coe_eq.mpr (.of_forall fun x ↦ ?_))
      simp)

/-- The isomorphism given by a basis sends a convergent power series to the germ at `p` of its sum
in the coordinates of `x - p`. -/
theorem analyticGermEquivOfBasis_apply (b : Module.Basis σ ℝ X) (p : X) (F : convergentSeries σ) :
    analyticGermEquivOfBasis b p F = analyticGermAt (analyticAt_seriesSum_repr b p F.2) := by
  rw [analyticGermEquivOfBasis, AlgEquiv.trans_apply, analyticGermEquiv_apply]
  rfl

end Equivalence

end Resolution
