module

public import EndpointMatrices.KTheory
public import KernelKZero.Arc

/-!
# The groups `K₀(C_Z)` and `K₀(C_Y)` for an arc and its boundary

Let `Z` be a closed arc of the circle `S¹ = ℝ ⧸ ℤ T`, and let `Y` be its boundary, which consists of
two points. Let `C_Z = C^∞(S¹) / I_Z` and `C_Y = C^∞(S¹) / I_Y`, where `I_C` is the ideal of the
functions which are flat on `C`. This file proves the part of Proposition 3.5 of the paper *Negative
algebraic K-theory of smooth kernel algebras*, label `prop:stationary-kzero`, which concerns these
algebras (`kZero_arc_functions`).

* For every point `z` of `Z`, the rank at `z` is an isomorphism `K₀(C_Z) → ℤ`.
* The ranks at the two endpoints are an isomorphism `K₀(C_Y) → ℤ²`.
* In terms of these isomorphisms the restriction map `K₀(C_Z) → K₀(C_Y)` is `n ↦ (n, n)`.

The algebra `C_Z` is isomorphic to the algebra of the smooth functions on an interval
(`arcToInterval_bijective`). If `Y` is a set of finitely many points of the circle, then the algebra
`C_Y` is isomorphic to a product of copies of `ℂ⟦X⟧` by Borel's lemma (`pointsToSeries_bijective`).
By the library `EndpointMatrices` an idempotent matrix over the algebra of the smooth functions on
an interval, or over `ℂ⟦X⟧`, is determined up to equivalence by its rank. This gives the groups
`K₀`.
-/

@[expose] public section

open BanachK EndpointMatrices HUnital KernelJets PowerSeries Set
open scoped ContDiff

namespace KernelKZero

section Eval

variable {Γ : AddSubgroup ℝ} {C C' : Set (ℝ ⧸ Γ)} {x : ℝ ⧸ Γ}

/-- The value of a smooth function at a point, as a homomorphism of rings. -/
def evalFunction (x : ℝ ⧸ Γ) : smoothFunctions Γ →+* ℂ where
  toFun f := f.1 x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evalFunction_apply (x : ℝ ⧸ Γ) (f : smoothFunctions Γ) : evalFunction x f = f.1 x := rfl

theorem evalFunction_eq_zero (hx : x ∈ C) {f : smoothFunctions Γ} (hf : f ∈ flatFunctionIdeal Γ C) :
    evalFunction x f = 0 := by
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact hf.2.eq_zero (x := b) hx

/-- The value of an element of `C_C = C^∞ / I_C` at a point of `C`. -/
noncomputable def FunctionQuotient.eval (hx : x ∈ C) : FunctionQuotient Γ C →+* ℂ :=
  lift (evalFunction x) fun _ hf ↦ evalFunction_eq_zero hx hf

theorem FunctionQuotient.eval_mk (hx : x ∈ C) (f : smoothFunctions Γ) :
    eval hx (mk C f) = f.1 x := rfl

/-- The value does not change under restriction. -/
theorem FunctionQuotient.eval_comp_restrict (h : C' ⊆ C) (hx : x ∈ C') :
    (eval hx).comp (restrict h) = eval (h hx) := hom_ext fun _ ↦ rfl

/-- The rank at a point `x` of `C`, as a homomorphism `K₀(C_C) → ℤ`. It sends the class of an
idempotent matrix over `C_C` to the rank of its value at `x`, see `rankAt_cls`. -/
noncomputable def rankAt (hx : x ∈ C) : KZero (FunctionQuotient Γ C) →+ ℤ :=
  rankHom (FunctionQuotient.eval hx)

theorem rankAt_cls (hx : x ∈ C) {n : ℕ} (P : Matrix (Fin n) (Fin n) (FunctionQuotient Γ C))
    (hP : IsIdempotentElem P) :
    rankAt hx (KZero.cls P hP) = (P.map (FunctionQuotient.eval hx)).rank :=
  rankHom_cls _ P hP

/-- The rank at a point does not change under restriction. -/
theorem rankAt_restrict (h : C' ⊆ C) (hx : x ∈ C') (c : KZero (FunctionQuotient Γ C)) :
    rankAt hx (KZero.map (FunctionQuotient.restrict h) c) = rankAt (h hx) c :=
  (rankHom_map _ _ c).trans
    (congrArg (fun φ ↦ rankHom φ c) (FunctionQuotient.eval_comp_restrict h hx))

end Eval

section Arc

variable {T a b : ℝ}

/-- The restriction of a smooth function on the circle to the interval `[a, b]`. -/
def restrictInterval (T a b : ℝ) :
    smoothFunctions (AddSubgroup.zmultiples T) →+* smoothExt a b where
  toFun f := smoothExt.ofContDiff (fun x : ℝ ↦ f.1 x) f.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem restrictInterval_apply (f : smoothFunctions (AddSubgroup.zmultiples T)) (x : Icc a b) :
    (restrictInterval T a b f).1 x = f.1 (x : ℝ) := rfl

/-- The homomorphism from `C_Z`, where `Z` is the image of `[a, b]`, to the algebra of the smooth
functions on `[a, b]`. -/
noncomputable def arcToInterval (T a b : ℝ) :
    FunctionQuotient (AddSubgroup.zmultiples T) (arc T a b) →+* smoothExt a b :=
  FunctionQuotient.lift (restrictInterval T a b) fun _ hf ↦ Subtype.ext (funext fun x ↦
    evalFunction_eq_zero (coe_mem_arc x.2) hf)

theorem arcToInterval_mk (f : smoothFunctions (AddSubgroup.zmultiples T)) :
    arcToInterval T a b (FunctionQuotient.mk _ f) = restrictInterval T a b f := rfl

/-- The homomorphism `arcToInterval` is linear over `ℂ`. -/
theorem arcToInterval_smul (c : ℂ) (x : FunctionQuotient (AddSubgroup.zmultiples T) (arc T a b)) :
    arcToInterval T a b (c • x) = c • arcToInterval T a b x := by
  obtain ⟨f, rfl⟩ := FunctionQuotient.mk_surjective x
  rfl

/-- The value at the point `[x]` is the value of the function on `[a, b]` at `x`. -/
theorem eval_arc_eq {x : ℝ} (hx : x ∈ Icc a b) :
    FunctionQuotient.eval (Γ := AddSubgroup.zmultiples T) (C := arc T a b) (coe_mem_arc hx) =
      (smoothExt.eval ⟨x, hx⟩).comp (arcToInterval T a b) := FunctionQuotient.hom_ext fun _ ↦ rfl

variable [Fact (0 < T)]

/-- For an arc `Z`, the image of `[a, b]`, the algebra `C_Z` is isomorphic to the algebra of the
smooth functions on `[a, b]`. The isomorphism `arcToInterval` is linear over `ℂ`
(`arcToInterval_smul`). -/
theorem arcToInterval_bijective (hab : a < b) (hb : b < a + T) :
    Function.Bijective (arcToInterval T a b) := by
  constructor
  · refine (injective_iff_map_eq_zero (arcToInterval T a b)).2 fun f hf ↦ ?_
    obtain ⟨f, rfl⟩ := FunctionQuotient.mk_surjective f
    rw [arcToInterval_mk] at hf
    refine FunctionQuotient.mk_eq_zero.2
      ((mem_flatFunctionIdeal_iff_eq_zero (arc_subset_closure_interior hab hb)).2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact congrFun (congrArg Subtype.val hf) ⟨x, hx⟩
  · intro f
    obtain ⟨F, hF, hFf⟩ := smoothExt.exists_contDiff_eqOn f
    obtain ⟨g, hg, hgx⟩ := exists_arcCoordinate hab.le hb
    refine ⟨FunctionQuotient.mk _ ⟨fun x ↦ F (g x), hF.comp hg⟩, Subtype.ext (funext fun x ↦ ?_)⟩
    rw [arcToInterval_mk, restrictInterval_apply, ← hFf x]
    exact congrArg F (hgx x x.2)

/-- Let `π : S → A` be an isomorphism of rings and `ε : A → ℂ` a homomorphism. If every idempotent
matrix over `A` whose image has rank `k` is equivalent to the identity matrix of size `k`, then the
rank is an isomorphism `K₀(S) → ℤ`. -/
theorem rankHom_comp_bijective {S A : Type*} [Ring S] [Ring A] {π : S →+* A}
    (hπ : Function.Bijective π) {ε : A →+* ℂ}
    (hε : ∀ (n k : ℕ) (p : Matrix (Fin n) (Fin n) A), IsIdempotentElem p → (p.map ε).rank = k →
      IdemEquiv p (1 : Matrix (Fin k) (Fin k) A)) :
    Function.Bijective (rankHom (ε.comp π)) := by
  have h₁ : Function.Bijective (RingHom.pi fun _ : Unit ↦ π) :=
    (Equiv.funUnique Unit A).symm.bijective.comp hπ
  exact (Equiv.funUnique Unit ℤ).bijective.comp
    (pi_rankHom_bijective h₁ (ε := fun _ ↦ ε) fun _ ↦ hε)

/-- **Proposition 3.5**, the group `K₀(C_Z)`: for every point `z` of the arc `Z`, the rank at `z` is
an isomorphism `K₀(C_Z) → ℤ`. -/
theorem rankAt_arc_bijective (hab : a < b) (hb : b < a + T) {z : AddCircle T}
    (hz : z ∈ arc T a b) : Function.Bijective (rankAt (Γ := AddSubgroup.zmultiples T) hz) := by
  obtain ⟨x, hx, rfl⟩ := hz
  change Function.Bijective (rankHom (FunctionQuotient.eval (coe_mem_arc hx)))
  rw [eval_arc_eq hx]
  exact rankHom_comp_bijective (arcToInterval_bijective hab hb) fun _ _ _ hp hk ↦
    idemEquiv_one_of_rank_eval_eq _ hp hk

omit [Fact (0 < T)] in
/-- The rank of a class in `K₀(C_Z)` does not depend on the point of the arc. -/
theorem rankAt_arc_eq (hab : a < b) {z z' : AddCircle T} (hz : z ∈ arc T a b)
    (hz' : z' ∈ arc T a b) (c : KZero (FunctionQuotient (AddSubgroup.zmultiples T) (arc T a b))) :
    rankAt hz c = rankAt hz' c := by
  obtain ⟨x, hx, rfl⟩ := hz
  obtain ⟨y, hy, rfl⟩ := hz'
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub c
  obtain ⟨d, -, hd, -⟩ := exists_eq_conj_diagIdem hab.le
    (isIdempotentElem_map (arcToInterval T a b) hp)
  change rankHom (FunctionQuotient.eval (coe_mem_arc hx)) _ =
    rankHom (FunctionQuotient.eval (coe_mem_arc hy)) _
  rw [eval_arc_eq hx, eval_arc_eq hy, map_sub, map_sub, rankHom_cls, rankHom_cls, rankHom_free,
    rankHom_free]
  exact congrArg (fun r : ℕ ↦ (r : ℤ) - k) ((hd ⟨x, hx⟩).trans (hd ⟨y, hy⟩).symm)

end Arc

section Points

variable {Γ : AddSubgroup ℝ} {ι : Type*} {p : ι → ℝ ⧸ Γ}

/-- The Taylor series at the point `p i` of an element of `C_Y`, where `Y` is the set of the points
`p i`. -/
noncomputable def pointsToSeries (ψ : ∀ i, LocalParam Γ (p i)) (i : ι) :
    FunctionQuotient Γ (range p) →+* ℂ⟦X⟧ :=
  FunctionQuotient.lift (scalarTaylor (ψ i)).toRingHom fun _ hf ↦
    congrFun ((scalarTaylor_pi_eq_zero_iff ψ).2 hf) i

theorem pointsToSeries_mk (ψ : ∀ i, LocalParam Γ (p i)) (i : ι) (f : smoothFunctions Γ) :
    pointsToSeries ψ i (FunctionQuotient.mk _ f) = scalarTaylor (ψ i) f := rfl

/-- The homomorphisms `pointsToSeries` are linear over `ℂ`. -/
theorem pointsToSeries_smul (ψ : ∀ i, LocalParam Γ (p i)) (i : ι) (c : ℂ)
    (x : FunctionQuotient Γ (range p)) :
    pointsToSeries ψ i (c • x) = c • pointsToSeries ψ i x := by
  obtain ⟨f, rfl⟩ := FunctionQuotient.mk_surjective x
  exact map_smul (scalarTaylor (ψ i)) c f

/-- The constant coefficient of the Taylor series is the value. -/
theorem constantCoeff_comp_pointsToSeries (ψ : ∀ i, LocalParam Γ (p i)) (i : ι) :
    (constantCoeff (R := ℂ)).comp (pointsToSeries ψ i) =
      FunctionQuotient.eval (mem_range_self i) := by
  refine FunctionQuotient.hom_ext fun f ↦ ?_
  change constantCoeff (scalarTaylor (ψ i) f) = f.1 (p i)
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scalarTaylor, iteratedDeriv_zero, (ψ i).map_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]

/-- For finitely many different points of a circle, the algebra `C_Y` is isomorphic to a product of
copies of `ℂ⟦X⟧`. The isomorphism is linear over `ℂ` (`pointsToSeries_smul`). -/
theorem pointsToSeries_bijective {T : ℝ} [Fact (0 < T)] [Finite ι] {p : ι → AddCircle T}
    (hp : Function.Injective p) (ψ : ∀ i, LocalParam (AddSubgroup.zmultiples T) (p i)) :
    Function.Bijective (RingHom.pi (pointsToSeries ψ)) := by
  constructor
  · refine (injective_iff_map_eq_zero (RingHom.pi (pointsToSeries ψ))).2 fun f hf ↦ ?_
    obtain ⟨f, rfl⟩ := FunctionQuotient.mk_surjective f
    exact FunctionQuotient.mk_eq_zero.2 ((scalarTaylor_pi_eq_zero_iff ψ).1 hf)
  · intro z
    obtain ⟨f, hf⟩ := scalarTaylor_pi_surjective hp ψ z
    exact ⟨FunctionQuotient.mk _ f, hf⟩

/-- For finitely many different points of a circle, the ranks at these points are an isomorphism
from `K₀(C_Y)` to a product of copies of `ℤ`. -/
theorem pi_rankAt_bijective {T : ℝ} [Fact (0 < T)] [Finite ι] {p : ι → AddCircle T}
    (hp : Function.Injective p) :
    Function.Bijective (AddMonoidHom.pi fun i ↦ rankAt (mem_range_self i) :
      KZero (FunctionQuotient (AddSubgroup.zmultiples T) (range p)) →+ ι → ℤ) := by
  have hψ (i : ι) : Nonempty (LocalParam (AddSubgroup.zmultiples T) (p i)) := by
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (p i)
    exact ⟨hb ▸ LocalParam.translation _ b⟩
  have h₁ := pi_rankHom_bijective (pointsToSeries_bijective hp fun i ↦ (hψ i).some)
    (ε := fun _ ↦ constantCoeff (R := ℂ)) fun _ _ _ _ hp hk ↦
      idemEquiv_one_of_rank_constantCoeff_eq hp hk
  simp only [constantCoeff_comp_pointsToSeries] at h₁
  exact h₁

end Points

section Boundary

variable {T a b : ℝ} [Fact (0 < T)]

theorem left_mem_frontier_arc (hab : a < b) (hb : b < a + T) :
    (a : AddCircle T) ∈ frontier (arc T a b) := by
  rw [frontier_arc hab hb]
  exact mem_insert _ _

theorem right_mem_frontier_arc (hab : a < b) (hb : b < a + T) :
    (b : AddCircle T) ∈ frontier (arc T a b) := by
  rw [frontier_arc hab hb]
  exact mem_insert_of_mem _ rfl

variable (T a b) in
/-- The two endpoints of an arc, as a family with two members. -/
def endpoints : Fin 2 → AddCircle T := ![(a : AddCircle T), (b : AddCircle T)]

theorem endpoints_injective (hab : a < b) (hb : b < a + T) :
    Function.Injective (endpoints T a b) := by
  have h := coe_left_ne_coe_right hab hb
  intro i j hij
  fin_cases i <;> fin_cases j
  exacts [rfl, (h hij).elim, (h hij.symm).elim, rfl]

theorem range_endpoints (hab : a < b) (hb : b < a + T) :
    range (endpoints T a b) = frontier (arc T a b) := by
  rw [frontier_arc hab hb]
  ext x
  simp only [endpoints, mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    mem_insert_iff, mem_singleton_iff, eq_comm]

/-- **Proposition 3.5**, the group `K₀(C_Y)`: the ranks at the two endpoints are an isomorphism
`K₀(C_Y) → ℤ²`. -/
theorem rankAt_frontier_bijective (hab : a < b) (hb : b < a + T) :
    Function.Bijective ((rankAt (Γ := AddSubgroup.zmultiples T) (left_mem_frontier_arc hab hb)).prod
      (rankAt (right_mem_frontier_arc hab hb))) := by
  have key : ∀ (Y : Set (AddCircle T)) (_ : range (endpoints T a b) = Y)
      (h₁ : (a : AddCircle T) ∈ Y) (h₂ : (b : AddCircle T) ∈ Y), Function.Bijective
        ((rankAt (Γ := AddSubgroup.zmultiples T) h₁).prod (rankAt h₂)) := by
    rintro _ rfl h₁ h₂
    exact (finTwoArrowEquiv ℤ).bijective.comp (pi_rankAt_bijective (endpoints_injective hab hb))
  exact key _ (range_endpoints hab hb) _ _

/-- **Proposition 3.5** for functions. Let `Z` be the image of `[a, b]` in the circle `ℝ ⧸ ℤ T`,
where `a < b < a + T`, and let `Y` be the boundary of `Z`, that is, the set of the endpoints `[a]`
and `[b]`.

* For every point `z` of `Z` the rank at `z` is an isomorphism `K₀(C_Z) → ℤ`.
* The ranks at the two endpoints are an isomorphism `K₀(C_Y) → ℤ²`.
* The restriction map `K₀(C_Z) → K₀(C_Y)` is `n ↦ (n, n)` in terms of the ranks: both ranks of the
  image of a class are equal to the rank of the class at any point of `Z`. -/
theorem kZero_arc_functions (hab : a < b) (hb : b < a + T) :
    (∀ (z : AddCircle T) (hz : z ∈ arc T a b),
      Function.Bijective (rankAt (Γ := AddSubgroup.zmultiples T) hz)) ∧
    Function.Bijective ((rankAt (Γ := AddSubgroup.zmultiples T) (left_mem_frontier_arc hab hb)).prod
      (rankAt (right_mem_frontier_arc hab hb))) ∧
    ∀ (c : KZero (FunctionQuotient (AddSubgroup.zmultiples T) (arc T a b))) (z : AddCircle T)
      (hz : z ∈ arc T a b),
      rankAt (left_mem_frontier_arc hab hb)
          (KZero.map (FunctionQuotient.restrict isClosed_arc.frontier_subset) c) = rankAt hz c ∧
        rankAt (right_mem_frontier_arc hab hb)
          (KZero.map (FunctionQuotient.restrict isClosed_arc.frontier_subset) c) = rankAt hz c :=
  ⟨fun _ hz ↦ rankAt_arc_bijective hab hb hz, rankAt_frontier_bijective hab hb, fun c _ hz ↦
    ⟨(rankAt_restrict _ _ c).trans (rankAt_arc_eq hab _ hz c),
      (rankAt_restrict _ _ c).trans (rankAt_arc_eq hab _ hz c)⟩⟩

end Boundary

end KernelKZero
