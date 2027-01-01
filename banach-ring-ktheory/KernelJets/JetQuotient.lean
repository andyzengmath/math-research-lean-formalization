module

public import KernelJets.Jets

/-!
# The algebra of jets of families of kernels

Let `Y` be a finite set of points `p i` of a circle, with a coordinate `ψ i` at every point, and let
`m` be the number of points. This file proves Proposition A.5 of the paper *Negative algebraic
K-theory of smooth kernel algebras*, label `prop:common-support-jet-quotient`.

* Let `𝓓_Y = 𝓓 / 𝓙_Y` be the quotient of the algebra of families of kernels by the ideal of the
  families which are flat at the points of `Y`, here `jetKernels p`. The Taylor series at these
  points define an isomorphism from `𝓓_Y` to the product `𝓣ᵐ` (`quotientJets ψ` and
  `quotientJets_bijective`).
* The evaluation `ev₀ : 𝓓_Y → 𝓑ᵐ` at the points `p i`, here `evalZero p`, has a section which is a
  homomorphism of algebras. The Taylor series of the image of `(K i)` under this section are the
  constant series `K i` (`exists_section`).
-/

@[expose] public section

open Filter HUnital MeasureTheory Set SmoothKernels Topology
open scoped ContDiff Nat

namespace KernelJets

/-- A homomorphism of algebras which vanishes on a two-sided ideal `J` induces a homomorphism on the
quotient. -/
def quotientLift {D E : Type*} [NonUnitalRing D] [Module ℂ D] [NonUnitalRing E] [Module ℂ E]
    (J : Submodule ℂ D) [IsTwoSidedIdeal J] (f : D →ₙₐ[ℂ] E) (h : ∀ x ∈ J, f x = 0) :
    (D ⧸ J) →ₙₐ[ℂ] E :=
  { J.liftQ (f : D →ₗ[ℂ] E) h with
    map_zero' := map_zero _
    map_mul' := by
      rintro ⟨a⟩ ⟨b⟩
      exact map_mul f a b }

theorem quotientLift_mk {D E : Type*} [NonUnitalRing D] [Module ℂ D] [NonUnitalRing E] [Module ℂ E]
    (J : Submodule ℂ D) [IsTwoSidedIdeal J] (f : D →ₙₐ[ℂ] E) (h : ∀ x ∈ J, f x = 0) (a : D) :
    quotientLift J f h (Submodule.Quotient.mk a) = f a := rfl

variable {Γ : AddSubgroup ℝ} {ι : Type*} {p : ι → ℝ ⧸ Γ}

/-- The quotient of `kernelFamilies Γ` by the ideal of the families which are flat at the points
`p i`. For a circle this is the algebra `𝓓_Y = 𝓓 / 𝓙_Y`, where `Y` is the set of these points. -/
abbrev jetKernels (p : ι → ℝ ⧸ Γ) : Type :=
  kernelFamilies Γ ⧸ (flatKernels Γ (range p)).toSubmodule

/-- The homomorphism from `jetKernels p` to a product of copies of `formalKernels` which is defined
by the Taylor series at the points `p i` in the coordinates `ψ i`. -/
noncomputable def quotientJets (ψ : ∀ i, LocalParam Γ (p i)) :
    jetKernels p →ₙₐ[ℂ] (ι → formalKernels) :=
  quotientLift _ (jets ψ) fun _ hK ↦ (jets_eq_zero_iff ψ).2 hK

theorem quotientJets_mk (ψ : ∀ i, LocalParam Γ (p i)) (K : kernelFamilies Γ) :
    quotientJets ψ (Submodule.Quotient.mk K) = jets ψ K := rfl

/-- The evaluation of families of kernels at the points `p i`, as a homomorphism from
`kernelFamilies Γ` to a product of copies of `lineKernels`. -/
noncomputable def evalHom (p : ι → ℝ ⧸ Γ) : kernelFamilies Γ →ₙₐ[ℂ] (ι → lineKernels) where
  toFun K i := kernelFamilies.eval (p i) K
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The evaluation at the points `p i` as a homomorphism from `jetKernels p` to a product of copies
of `lineKernels`. For `m` points of a circle this is `ev₀ : 𝓓_Y → 𝓑ᵐ`. By `quotientJets_apply_zero`
its value is the family of the constant coefficients of the Taylor series. -/
noncomputable def evalZero (p : ι → ℝ ⧸ Γ) : jetKernels p →ₙₐ[ℂ] (ι → lineKernels) :=
  quotientLift _ (evalHom p) fun K hK ↦ funext fun i ↦ Subtype.ext (funext fun z ↦ by
    obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (p i)
    have h : K.1 ((b : ℝ ⧸ Γ), z) = 0 :=
      (mem_flatKernels.1 hK).eq_zero (x := (b, z)) ⟨⟨i, hb.symm⟩, mem_univ z⟩
    change K.1 (p i, z) = 0
    rw [← hb]
    exact h)

theorem evalZero_mk (p : ι → ℝ ⧸ Γ) (K : kernelFamilies Γ) (i : ι) :
    evalZero p (Submodule.Quotient.mk K) i = kernelFamilies.eval (p i) K := rfl

/-- The constant coefficients of the Taylor series are given by `ev₀`. -/
theorem quotientJets_apply_zero (ψ : ∀ i, LocalParam Γ (p i)) (K : jetKernels p) (i : ι) :
    (quotientJets ψ K i).1 0 = evalZero p K i := by
  obtain ⟨K, rfl⟩ := Submodule.Quotient.mk_surjective _ K
  exact taylorCoeff_zero (ψ i) K

theorem quotientJets_injective (ψ : ∀ i, LocalParam Γ (p i)) :
    Function.Injective (quotientJets ψ) := by
  refine (injective_iff_map_eq_zero _).2 fun K hK ↦ ?_
  obtain ⟨K, rfl⟩ := Submodule.Quotient.mk_surjective _ K
  exact (Submodule.Quotient.mk_eq_zero _).2 ((jets_eq_zero_iff ψ).1 hK)

/-- The homomorphism which sends the kernels `K i` to the constant power series `K i`. -/
noncomputable def constHom (ι : Type*) : (ι → lineKernels) →ₙₐ[ℂ] (ι → formalKernels) where
  toFun K i := formalKernels.const (K i)
  map_smul' c K := funext fun i ↦ Subtype.ext (funext fun
    | 0 => rfl
    | _ + 1 => (smul_zero c).symm)
  map_zero' := funext fun i ↦ Subtype.ext (funext fun
    | 0 => rfl
    | _ + 1 => rfl)
  map_add' K L := funext fun i ↦ Subtype.ext (funext fun
    | 0 => rfl
    | _ + 1 => (add_zero (0 : lineKernels)).symm)
  map_mul' K L := funext fun i ↦ Subtype.ext (funext fun n ↦ by
    change (formalKernels.const (K i * L i)).1 n =
      (formalKernels.const (K i) * formalKernels.const (L i)).1 n
    rw [formalKernels.const_mul_apply]
    cases n with
    | zero => rfl
    | succ n => exact (mul_zero (K i)).symm)

section Circle

variable {T : ℝ} [Fact (0 < T)] [Finite ι] {p : ι → AddCircle T}

/-- The first part of **Proposition A.5**. For finitely many different points `p i` of a circle with
coordinates `ψ i`, the Taylor series define an isomorphism of algebras from `𝓓_Y` to `𝓣ᵐ`. -/
theorem quotientJets_bijective (hp : Function.Injective p)
    (ψ : ∀ i, LocalParam (AddSubgroup.zmultiples T) (p i)) :
    Function.Bijective (quotientJets ψ) :=
  ⟨quotientJets_injective ψ, fun x ↦
    let ⟨K, hK⟩ := jets_surjective hp ψ x
    ⟨Submodule.Quotient.mk K, hK⟩⟩

/-- The second part of **Proposition A.5**. For finitely many different points `p i` of a circle
there is a homomorphism of algebras `s : 𝓑ᵐ → 𝓓_Y` with `ev₀ (s K) = K`. The Taylor series of `s K`
in the given coordinates are constant. -/
theorem exists_section (hp : Function.Injective p)
    (ψ : ∀ i, LocalParam (AddSubgroup.zmultiples T) (p i)) :
    ∃ s : (ι → lineKernels) →ₙₐ[ℂ] jetKernels p, (∀ K, evalZero p (s K) = K) ∧
      ∀ K i, quotientJets ψ (s K) i = formalKernels.const (K i) := by
  obtain ⟨g, hg₁, hg₂⟩ := Function.bijective_iff_has_inverse.1 (quotientJets_bijective hp ψ)
  refine ⟨((quotientJets ψ).inverse g hg₁ hg₂).comp (constHom ι), fun K ↦ funext fun i ↦ ?_,
    fun K i ↦ congrFun (hg₂ (constHom ι K)) i⟩
  rw [← quotientJets_apply_zero ψ]
  exact congrArg (fun x : ι → formalKernels ↦ (x i).1 0) (hg₂ (constHom ι K))

end Circle

end KernelJets
