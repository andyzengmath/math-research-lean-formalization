module

public import HUnital.IntervalIdeal
public import KernelJets.TaylorCircle
public import KernelJets.TaylorFlat

/-!
# Taylor series of smooth functions on a circle and on an interval

This file proves Corollary A.4 of the paper *Negative algebraic K-theory of smooth kernel algebras*,
label `cor:scalar-borel-quotients`.

Let `Γ` be a subgroup of `ℝ`. The algebra of the smooth functions on `ℝ ⧸ Γ` is `smoothFunctions Γ`.
For a coordinate `ψ` at a point `x` of `ℝ ⧸ Γ` the Taylor series at `x` is the homomorphism
`scalarTaylor ψ` from this algebra to `ℂ⟦X⟧`.

* For a circle `ℝ ⧸ ℤ T` with `T > 0` it is surjective (`scalarTaylor_surjective`). Its kernel is
  the ideal of the functions which are flat at `x` (`scalarTaylor_eq_zero_iff`).
* For finitely many different points of a circle, the Taylor series at these points define a
  surjective homomorphism to a product of copies of `ℂ⟦X⟧` (`scalarTaylor_pi_surjective`). Its
  kernel is the ideal of the functions which are flat at all these points
  (`scalarTaylor_pi_eq_zero_iff`).
* For an interval `[a, b]` with `a < b`, the Taylor series at the two endpoints define a surjective
  homomorphism from `C^∞_ext([a, b]; ℂ)` to `ℂ⟦X⟧ × ℂ⟦X⟧`, and its kernel consists of the functions
  which are flat at both endpoints (`taylorPair_surjective_and_eq_zero_iff`). Both facts are taken
  from the libraries `EndpointMatrices` and `HUnital`.
-/

@[expose] public section

open EndpointMatrices HUnital PowerSeries Set
open scoped ContDiff Nat

namespace KernelJets

/-- The algebra of the smooth functions on `ℝ ⧸ Γ`. A function is smooth if the corresponding
periodic function on the line is smooth. -/
def smoothFunctions (Γ : AddSubgroup ℝ) : Subalgebra ℂ (ℝ ⧸ Γ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ fun x : ℝ ↦ f x}
  mul_mem' {f g} hf hg := (ContDiff.mul hf hg : ContDiff ℝ ∞ fun x : ℝ ↦ f x * g x)
  add_mem' {f g} hf hg := (ContDiff.add hf hg : ContDiff ℝ ∞ fun x : ℝ ↦ f x + g x)
  algebraMap_mem' c := (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ ↦ c)

variable {Γ : AddSubgroup ℝ} {x : ℝ ⧸ Γ}

theorem mem_smoothFunctions {f : ℝ ⧸ Γ → ℂ} :
    f ∈ smoothFunctions Γ ↔ ContDiff ℝ ∞ fun x : ℝ ↦ f x := .rfl

/-- A smooth function on `ℝ ⧸ Γ` in a coordinate is smooth. -/
theorem smoothFunctions.contDiff_comp (f : smoothFunctions Γ) (ψ : LocalParam Γ x) :
    ContDiff ℝ ∞ fun y ↦ f.1 (ψ y) :=
  (mem_smoothFunctions.1 f.2).comp ψ.contDiff

/-- The Taylor series at the point `x` of `ℝ ⧸ Γ` in the coordinate `ψ`, as a homomorphism of
algebras. The coefficient of index `j` of the image of `f` is `(d/dy)ʲ f(ψ(y)) / j!` at `y = 0`. -/
noncomputable def scalarTaylor (ψ : LocalParam Γ x) : smoothFunctions Γ →ₐ[ℂ] ℂ⟦X⟧ where
  toFun f := .mk fun j ↦ iteratedDeriv j (fun y ↦ f.1 (ψ y)) 0 / (j ! : ℂ)
  map_one' := by
    ext j
    change coeff j (.mk fun j ↦ iteratedDeriv j (fun _ ↦ (1 : ℂ)) 0 / (j ! : ℂ)) = _
    rw [coeff_mk, iteratedDeriv_const, coeff_one]
    split_ifs with hj <;> simp [hj]
  map_mul' f g := by
    have h (f : smoothFunctions Γ) (j : ℕ) : ContDiffAt ℝ j (fun y ↦ f.1 (ψ y)) 0 :=
      (smoothFunctions.contDiff_comp f ψ).contDiffAt.of_le (mod_cast le_top)
    ext n
    change coeff n (.mk fun j ↦
      iteratedDeriv j (fun y ↦ f.1 (ψ y) * g.1 (ψ y)) 0 / (j ! : ℂ)) = _
    simp only [coeff_mul, coeff_mk]
    exact iteratedDeriv_mul_div_factorial (h f n) (h g n)
  map_zero' := by
    ext j
    change coeff j (.mk fun j ↦ iteratedDeriv j (fun _ ↦ (0 : ℂ)) 0 / (j ! : ℂ)) = _
    simp
  map_add' f g := by
    have h (f : smoothFunctions Γ) (j : ℕ) : ContDiffAt ℝ j (fun y ↦ f.1 (ψ y)) 0 :=
      (smoothFunctions.contDiff_comp f ψ).contDiffAt.of_le (mod_cast le_top)
    ext j
    change coeff j (.mk fun j ↦
      iteratedDeriv j (fun y ↦ f.1 (ψ y) + g.1 (ψ y)) 0 / (j ! : ℂ)) = _
    rw [coeff_mk, iteratedDeriv_fun_add (h f j) (h g j), map_add, coeff_mk, coeff_mk, add_div]
  commutes' c := by
    ext j
    change coeff j (.mk fun j ↦ iteratedDeriv j (fun _ ↦ c) 0 / (j ! : ℂ)) = coeff j (C c)
    rw [coeff_mk, iteratedDeriv_const, coeff_C]
    split_ifs with hj <;> simp [hj]

theorem coeff_scalarTaylor (ψ : LocalParam Γ x) (f : smoothFunctions Γ) (j : ℕ) :
    coeff j (scalarTaylor ψ f) = iteratedDeriv j (fun y ↦ f.1 (ψ y)) 0 / j ! :=
  coeff_mk j fun j ↦ iteratedDeriv j (fun y ↦ f.1 (ψ y)) 0 / (j ! : ℂ)

/-- The kernel of the Taylor map at the point `x` is the ideal of the functions which are flat at
`x`. This is the statement on the kernel in the first part of **Corollary A.4**. -/
theorem scalarTaylor_eq_zero_iff (ψ : LocalParam Γ x) {f : smoothFunctions Γ} :
    scalarTaylor ψ f = 0 ↔ f.1 ∈ flatFunctionsQuotient Γ {x} := by
  have h₁ : ContDiff ℝ ∞ fun x : ℝ ↦ f.1 x := f.2
  have h₂ : f.1 ∈ flatFunctionsQuotient Γ {x} ↔
      IsFlatOn (fun q : ℝ × ℝ ↦ f.1 q.1) ({b : ℝ | (b : ℝ ⧸ Γ) = x} ×ˢ univ) := by
    refine ⟨fun h ↦ (isFlatOn_comp h.2 h₁ contDiff_fst).mono fun q hq ↦ hq.1, fun h ↦ ⟨h₁, ?_⟩⟩
    exact (isFlatOn_comp h (h₁.comp contDiff_fst) (contDiff_id.prodMk contDiff_const)).mono
      (A' := {b : ℝ | (b : ℝ ⧸ Γ) ∈ ({x} : Set (ℝ ⧸ Γ))}) fun b hb ↦ ⟨hb, mem_univ (0 : ℝ)⟩
  rw [h₂, isFlatOn_iff_taylor (F := fun q : (ℝ ⧸ Γ) × ℝ ↦ f.1 q.1) ψ (h₁.comp contDiff_fst),
    PowerSeries.ext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [coeff_scalarTaylor, map_zero, div_eq_zero_iff,
    or_iff_left (Nat.cast_ne_zero.2 j.factorial_ne_zero)]
  exact ⟨fun h _ ↦ h, fun h ↦ h 0⟩

/-- The kernel of the product of the Taylor maps at the points `p i` is the ideal of the functions
which are flat at all these points. -/
theorem scalarTaylor_pi_eq_zero_iff {ι : Type*} {p : ι → ℝ ⧸ Γ} (ψ : ∀ i, LocalParam Γ (p i))
    {f : smoothFunctions Γ} : AlgHom.pi (fun i ↦ scalarTaylor (ψ i)) f = 0 ↔
      f.1 ∈ flatFunctionsQuotient Γ (range p) := by
  refine ⟨fun h ↦ ⟨f.2, fun j b ⟨i, hi⟩ ↦ ?_⟩, fun h ↦ funext fun i ↦ ?_⟩
  · exact ((scalarTaylor_eq_zero_iff (ψ i)).1 (congrFun h i)).2 j b hi.symm
  · exact (scalarTaylor_eq_zero_iff (ψ i)).2 ⟨f.2, h.2.mono fun b hb ↦ ⟨i, hb.symm⟩⟩

/-- Let `p i` be finitely many different points of a circle with coordinates `ψ i`. There is a
smooth function on the circle with given Taylor series at these points. -/
theorem scalarTaylor_pi_surjective {T : ℝ} [Fact (0 < T)] {ι : Type*} [Finite ι]
    {p : ι → AddCircle T} (hp : Function.Injective p)
    (ψ : ∀ i, LocalParam (AddSubgroup.zmultiples T) (p i)) :
    Function.Surjective (AlgHom.pi fun i ↦ scalarTaylor (ψ i)) := by
  intro a
  -- the parameter space is a point
  obtain ⟨F, hF, -, hFa⟩ := exists_taylor_eq (P := Fin 0 → ℝ) hp ψ isCompact_univ
    (a := fun i j _ ↦ coeff j (a i)) (fun _ _ ↦ contDiff_const) fun _ _ ↦ subset_univ _
  refine ⟨⟨fun x ↦ F (x, 0), hF.comp (contDiff_id.prodMk contDiff_const)⟩,
    funext fun i ↦ PowerSeries.ext fun j ↦ ?_⟩
  exact (coeff_scalarTaylor (ψ i) _ j).trans (hFa i j 0)

/-- The first part of **Corollary A.4**. The Taylor map from the algebra of the smooth functions on
a circle to `ℂ⟦X⟧`, at a given point and in a given coordinate, is surjective. -/
theorem scalarTaylor_surjective {T : ℝ} [Fact (0 < T)] {x : AddCircle T}
    (ψ : LocalParam (AddSubgroup.zmultiples T) x) : Function.Surjective (scalarTaylor ψ) := by
  intro a
  obtain ⟨f, hf⟩ := scalarTaylor_pi_surjective (ι := Unit) (p := fun _ ↦ x)
    (Function.injective_of_subsingleton _) (fun _ ↦ ψ) fun _ ↦ a
  exact ⟨f, congrFun hf ()⟩

/-- The second part of **Corollary A.4**. For `a < b` the Taylor series at the endpoints define a
surjective homomorphism from `C^∞_ext([a, b]; ℂ)` to `ℂ⟦X⟧ × ℂ⟦X⟧`. A function belongs to its kernel
if and only if all its derivatives vanish at both endpoints. The derivatives are those of an
arbitrary smooth function `g` on the line which extends the given one. Such a function exists by
`smoothExt.exists_contDiff_eqOn`. By definition this kernel is the ideal
`HUnital.intervalFlatIdeal h`. -/
theorem taylorPair_surjective_and_eq_zero_iff {a b : ℝ} (h : a < b) :
    Function.Surjective (taylorPair h) ∧
      ∀ (f : smoothExt a b) (g : ℝ → ℂ), ContDiff ℝ ∞ g → (∀ x : Icc a b, g x = f.1 x) →
        (taylorPair h f = 0 ↔ ∀ j : ℕ, iteratedDeriv j g a = 0 ∧ iteratedDeriv j g b = 0) :=
  ⟨taylorPair_surjective h, fun _ _ hg hgf ↦ mem_intervalFlatIdeal_iff h hg hgf⟩

end KernelJets
