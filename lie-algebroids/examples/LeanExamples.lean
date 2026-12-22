import GlobalResolutions
import Mathlib.Algebra.Homology.Single
import Mathlib.CategoryTheory.Limits.Unit

/-!
# Checks of the hypotheses in the Lean companion

From the directory of GlobalResolutions 0.1.0, run
`lake env lean examples/LeanExamples.lean`
after `lake build`.

The first example passes the local extension conclusion of the comparison
theorem to the results on coefficient objects and Hom complexes. The second
compares common derivative control with bounds for each word separately.
-/

noncomputable section

namespace ResolutionExample

open CategoryTheory CategoryTheory.SimplicialCategory MonoidalCategory CategoryTheory.Limits
open GlobalResolutions
open scoped Simplicial ZeroObject

/- Two labels for the same degree-zero resolution. Each mapping space is terminal. -/
inductive Labels where
  | first
  | second

instance : Nonempty Labels := ⟨.first⟩

instance : Category.{0} Labels where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

abbrev oneSpace : SSet.{0} := 𝟙_ SSet

theorem uniqueMap {K : SSet.{0}} (f g : K ⟶ oneSpace) : f = g :=
  CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _

instance : SimplicialCategory Labels where
  Hom _ _ := oneSpace
  id _ := 𝟙 oneSpace
  comp _ _ _ := CartesianMonoidalCategory.fst _ _
  id_comp _ _ := uniqueMap _ _
  comp_id _ _ := uniqueMap _ _
  assoc _ _ _ _ := uniqueMap _ _
  homEquiv := {
    toFun := fun _ => 𝟙 oneSpace
    invFun := fun _ => ()
    left_inv := fun _ => rfl
    right_inv := fun _ => uniqueMap _ _ }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := uniqueMap _ _

/- The strict category has one object. Its complex is ℚ in degree zero. -/
abbrev C := Discrete PUnit.{1}

def star : C := ⟨⟨⟩⟩

def arrow (X Y : C) : X ⟶ Y := eqToHom (Subsingleton.elim _ _)

def represent (K : SSet.{0}) (Z : C) : (K ⟶ oneSpace) ≃ (star ⟶ Z) where
  toFun _ := arrow _ _
  invFun _ := CartesianMonoidalCategory.isTerminalTensorUnit.from _
  left_inv _ := uniqueMap _ _
  right_inv _ := Subsingleton.elim _ _

def frame : Frame.{0, 0, 0} star where
  maps := (CategoryTheory.Functor.const _).obj oneSpace
  cell _ := 𝟭 _
  matching _ := 𝟭 _
  restrict _ := 𝟙 _
  const₀ := 𝟙 _
  cellRep _ Z := represent _ Z
  matchRep _ Z := represent _ Z
  cell_natural := by
    intros
    exact Subsingleton.elim _ _
  match_natural := by
    intros
    exact Subsingleton.elim _ _
  restrict_rep := fun _ _ _ => Subsingleton.elim _ _

abbrev V := ModuleCat.{0} ℚ

def sections : C ⥤ ChainComplex V ℤ := (CategoryTheory.Functor.const _).obj
  ((HomologicalComplex.single V (.down ℤ) 0).obj (ModuleCat.of ℚ ℚ))

theorem allTrivial {Y Z : C} (p : Y ⟶ Z) : trivialFibrations sections p := by
  constructor
  · change QuasiIso (𝟙 _)
    exact (HomotopyEquiv.refl _).quasiIso_hom
  · intro i
    change Epi (𝟙 _)
    infer_instance

def rho : ℚ →ₗ[ℚ] ℚ := LinearMap.id

theorem rho_injective : Function.Injective rho := fun _ _ h => h

def identify : ℚ ≃ Cotensor.pullback rho (1 : ℚ) :=
  (Cotensor.constantEquiv rho 1 LinearMap.id rfl rho_injective).toEquiv

abbrev carrier : C ⥤ Type := (Functor.const _).obj ℚ

instance : carrier.Faithful where
  map_injective _ := Subsingleton.elim _ _

theorem concentrated (i : ℤ) (hi : i ≠ 0) : IsZero ((sections.obj star).X i) :=
  HomologicalComplex.isZero_single_obj_X _ _ (ModuleCat.of ℚ ℚ) _ hi

theorem comparison :
    Coherent.LocalExtension Labels ∧ ContractibleKan (SimplicialNerve Labels) := by
  have model (A B : Labels) : sHom A B ≅ frame.maps.obj star := Iso.refl oneSpace
  have cof : LiftsAgainst star (trivialFibrations sections) := by
    intro X Y p _ a
    exact ⟨arrow _ _, Subsingleton.elim _ _⟩
  have h := coherent_resolutions sections star concentrated
    (fun _ => star) (fun _ => star) (fun _ => frame)
    (fun _ => 𝟙 star) (fun _ => 𝟙 star) (fun _ => (allTrivial _).1) model
    (fun _ => cof) (fun _ {_ _} p _ n => allTrivial (frame.relative p n))
    carrier (𝟙 carrier) rho rho_injective (fun _ => ℚ) (fun _ => 1) (fun _ _ => identify)
    (by
      intro A n x
      rfl)
  exact ⟨h.2.1, h.2.2.2.2⟩

open GlobalResolutions.Raw GlobalResolutions.Integration HomologicalComplex

/-- The twist of a trivial local system has identity on every edge. -/
def edgeOnly (X : SSet) (R : Type*) [Ring R] : Cochain X R :=
  ⟨fun p _ => if p = 1 then 1 else 0⟩

def trivialTwist (X : SSet) (R : Type*) [Ring R] [Coeff R] :
    TwistedPrism.Twisting (algebra X R) where
  r := edgeOnly X R
  degree := by
    intro n σ
    simp only [edgeOnly]
    split
    · subst n
      simpa using Coeff.one_mem (R := R)
    · exact (Coeff.grade _).zero_mem
  mc := by
    let e := edgeOnly X R
    change differential e + e * e = 0
    ext n σ
    match n with
    | 0 => simp [e, edgeOnly, Cochain.mul_val]
    | 1 => simp [e, edgeOnly, Cochain.mul_val, splits_succ_left, Prism.innerCochain]
    | 2 =>
      simp [e, edgeOnly, Cochain.mul_val, splits_succ_left, Prism.innerCochain,
        Prism.inner]
    | n + 3 =>
      rw [Cochain.add_val, differential_succ, Cochain.mul_val,
        splits_succ_left, splits_succ_left]
      simp [e, edgeOnly, Prism.innerCochain, Prism.inner]

theorem unitTwist (X : SSet) (R : Type*) [Ring R] [Coeff R] :
    (trivialTwist X R).r.StrictUnit := by
  constructor
  · intro a
    rfl
  · intro n i σ
    rfl

attribute [local instance] mappingEnrichment

/-- The enriched diagram is constant at the standard interval. -/
def interval : @EnrichedFunctor SSet.{0} _ _ Labels _ SSet.{0} mappingEnrichment where
  obj _ := Δ[1]
  map _ _ := {
    app _ := ↾fun _ => CartesianMonoidalCategory.fst _ _
    naturality := by
      intro n m α
      refine ConcreteCategory.hom_ext _ _ fun _ => ?_
      rfl }
  map_id _ := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl
  map_comp _ _ _ := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ => ?_
    rfl

def weights : Fin 3 → ℤ := fun i => i.val - (1 : ℤ)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

local instance : Coeff Mat := matrixCoeff ℝ weights

/-- On each real chart allow all simplex families with the identity frame. -/
def frames (k : Labels) : Plots (matrixTests weights) (interval.obj k) where
  family _ _ _ a := ∀ i t, a i t = 1
  degree ha j t := by
    rw [ha j t, Units.val_one]
    exact Coeff.one_mem
  restrict ha := by
    intro m θ j t
    exact ha _ t

theorem respects : RespectsPlots interval frames := by
  intro _ _ _ _ _ _ _ _ _ ha
  exact ha

theorem fixes : FixedBase interval := by
  intro _ _ _ _ _ _
  rfl

theorem admissible (k : Labels) :
    (frames k).Admissible (trivialTwist (interval.obj k) Mat) := by
  refine ⟨?_, unitTwist _ _⟩
  intro U n x a ha
  change (∀ i t, a i t = 1) at ha
  have h : a = fun _ _ => 1 := funext fun j => funext (ha j)
  subst a
  refine ⟨fun _ => if n = 1 then (1 : Mat) else 0, fun t => ?_, fun _ _ => contDiffOn_const⟩
  simp [Plots.coords_apply, trivialTwist, edgeOnly]

/-- Apply the same extension property to pullback on the twisted Hom complex. -/
theorem homComparison (a b : Labels) (f : a ⟶ b) :
    homotopyEquivalences _ _ (Plots.pullHom (respects.map f) (admissible b) (admissible b)) :=
  comparison_on_Homs comparison.1 respects fixes f (admissible b) (admissible b)

/-- The object comparison supplies mutually inverse closed cochains. -/
theorem objectComparison (a b : Labels) (f : a ⟶ b) :
    let F := endpoint Mat ((underlying interval).map f)
    let A := trivialTwist (interval.obj a) Mat
    ∃ W : TwistedPrism.Twisting (algebra (interval.obj b) Mat), (frames b).Admissible W ∧
      (frames a).Admissible (F.pull W) ∧
      ∃ U M : Cochain (interval.obj a) Mat, U ∈ (frames a).morphisms ∧ M ∈ (frames a).morphisms ∧
        U ∈ grade (interval.obj a) Mat 0 ∧ TwistedPrism.Inverse (algebra (interval.obj a) Mat) U M ∧
        (algebra (interval.obj a) Mat).D (F.pull W) A 0 U = 0 ∧
        (algebra (interval.obj a) Mat).D A (F.pull W) 0 M = 0 :=
  comparison_on_objects comparison.1 respects fixes f (admissible a)

#print axioms comparison
#print axioms homComparison
#print axioms objectComparison

end ResolutionExample

namespace WordExample

open GlobalResolutions GlobalResolutions.Kernel Set MeasureTheory
open scoped ContDiff

/-- For a smooth word the common bound at almost every integration point
is equivalent to the same bound almost everywhere for each parameter. -/
theorem simultaneousBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U K : Set E} {N d m : ℕ} {C : ℝ}
    (w : Kernel.Word U F N d) (hU : IsOpen U) (hK : IsCompact K) (sub : K ⊆ U) :
    w.Bounded K m C ↔
    ∀ x ∈ K, ∀ᵐ t ∂Kernel.measure N d, ‖iteratedFDeriv ℝ m (fun y => w.value y t) x‖ ≤ C := by
  constructor
  · intro h x hx
    filter_upwards [h] with t ht using ht x hx
  · intro h
    obtain ⟨D, count, inside, dense⟩ := TopologicalSpace.exists_countable_dense_subset K
    have bounds : ∀ᵐ t ∂Kernel.measure N d,
        ∀ x ∈ D, ‖iteratedFDeriv ℝ m (fun y => w.value y t) x‖ ≤ C :=
      (ae_ball_iff count).mpr fun x hx => h x (inside hx)
    filter_upwards [bounds, w.smooth] with t ht smooth
    have cont : ContinuousOn (iteratedFDeriv ℝ m (fun y => w.value y t)) U :=
      ContinuousOn.continuousOn_iteratedFDeriv smooth hU (by simp)
    have subU : closure D ⊆ U := (closure_minimal inside hK.isClosed).trans sub
    intro x hx
    exact le_on_closure ht (cont.norm.mono subU) continuousOn_const (dense hx)

/- One unmarked word in each length, with p = 1 and k = 0. -/
def slot (n : ℕ) : NormalSeries.WordCount.Word Unit (fun _ => 1) 1 0 0 n where
  higher := 0
  mark := Fin.elim0
  derivative := Fin.elim0
  distinct := fun i => Fin.elim0 i
  positive := fun i => Fin.elim0 i
  high := fun i => Fin.elim0 i
  surplus := by simp

def constantWord (v : ℝ) (N d : ℕ) : Kernel.Word (univ : Set ℝ) ℝ N d where
  value _ _ := v
  smooth := Filter.Eventually.of_forall fun _ => contDiffOn_const
  measurable _ _ _ := aestronglyMeasurable_const

def series (a : ℕ → ℝ) : Kernel.Family (univ : Set ℝ) ℝ Unit (fun _ => 1) 1 0 0 where
  words n := {slot n}
  term n _ := constantWord (a n) _ _

theorem terms (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (series a).group n x = (n.factorial : ℝ)⁻¹ * a n := by
  simp only [Family.group, series, Finset.sum_singleton, slot, Word.integral,
    constantWord, Kernel.measure, Nat.add_zero]
  rw [setIntegral_const]
  simp [measureReal_def, domain_volume]

theorem localBounds (v : ℝ) (N d : ℕ) : (constantWord v N d).LocalBounds := by
  intro K _ _ m
  refine ⟨‖v‖, ?_⟩
  apply Filter.Eventually.of_forall
  intro t x _
  change ‖iteratedFDeriv ℝ m (fun _ : ℝ => v) x‖ ≤ _
  cases m with
  | zero => simp
  | succ m => simp [iteratedFDeriv_succ_const]

theorem controlled : (series fun _ => 1).Controlled := by
  intro K _ _ m
  refine ⟨1, 1, 0, zero_le_one, zero_le_one, ?_⟩
  intro n w _
  apply Filter.Eventually.of_forall
  intro t x _
  change ‖iteratedFDeriv ℝ m (fun _ : ℝ => (1 : ℝ)) x‖ ≤ _
  cases m with
  | zero => simp
  | succ m => simp [iteratedFDeriv_succ_const]

/-- For the integrand one the series sums to the real number exp(1). -/
theorem sumOne (x : ℝ) :
    HasSum (fun n => (series fun _ => 1).group n x) (Real.exp 1) := by
  rw [Real.exp_eq_exp_ℝ]
  simpa only [terms, one_pow, one_div, mul_one] using
    NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)

/-- The common derivative bound gives a smooth sum for the integrand one. -/
theorem smooth :
    ContDiffOn ℝ ∞ (fun x => ∑' n, (series fun _ => 1).group n x) univ :=
  (Family.smooth_series controlled isOpen_univ).1

def factorials := series fun n => (n.factorial : ℝ)

theorem integralOne (n : ℕ) (x : ℝ) : factorials.group n x = 1 := by
  rw [factorials, terms]
  simp [Nat.factorial_ne_zero]

theorem divergent (x : ℝ) : ¬Summable (fun n => factorials.group n x) := by
  intro h
  simp only [integralOne] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- Local bounds on each word are compatible with divergence at every point. -/
theorem separateBounds :
    (∀ n w, w ∈ factorials.words n → (factorials.term n w).LocalBounds) ∧
    ¬factorials.Controlled ∧ ∀ x : ℝ, ¬Summable (fun n => factorials.group n x) := by
  refine ⟨fun n _ _ => localBounds n.factorial _ _, ?_, divergent⟩
  intro h
  have b := (h.derivatives isOpen_univ).values (subset_univ {0}) isCompact_singleton
  exact divergent 0 (b.summable_norm (mem_singleton (0 : ℝ))).of_norm

#print axioms simultaneousBound
#print axioms terms
#print axioms sumOne
#print axioms smooth
#print axioms separateBounds

end WordExample

end
