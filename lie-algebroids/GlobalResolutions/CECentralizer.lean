module

public import GlobalResolutions.CEUniversal
public import GlobalResolutions.BalancedModule
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

@[expose] public section

/-!
# Evaluation with a coefficient map central on the chosen images

The triangular matrices used for a derivation take values in a
noncommutative algebra. The image of A need only commute with the
specified generators. Restriction to the centralizer turns this
condition into an ordinary A-algebra problem.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] [Algebra ℝ A] (E : ℕ → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

theorem lift_centralizer {T : Type*} [Ring T] [Algebra ℝ T] (f : A →ₐ[ℝ] T)
    (v : ∀ i, E i →+ T)
    (hf : ∀ a i x, f a * v i x = v i x * f a)
    (ha : ∀ i a x, v i (a • x) = f a * v i x)
    (hs : ∀ i j x y, v i x * v j y = koszul (degree i * degree j) • (v j y * v i x)) :
    ∃ F : Split A E →ₐ[ℝ] T,
      (∀ a, F (algebraMap A (Split A E) a) = f a) ∧
      (∀ i x, F (symbol A E i x) = v i x) := by
  let Z := Subalgebra.centralizer ℝ (Set.range f)
  have hfZ (a : A) : f a ∈ Z := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  let c := f.codRestrict Z hfZ
  have hcomm (a : A) (z : Z) : c.toRingHom a * z = z * c.toRingHom a :=
    Subtype.ext ((Subalgebra.mem_centralizer_iff ℝ).mp z.property (f a) ⟨a, rfl⟩)
  let _ := c.toRingHom.toAlgebra' hcomm
  have : IsScalarTower ℝ A Z :=
    IsScalarTower.of_algebraMap_eq (fun r => (c.commutes r).symm)
  have hv (i) (x : E i) : v i x ∈ Z := by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨a, rfl⟩
    exact hf a i x
  let w (i) : E i →ₗ[A] Z :=
    { toFun := fun x => ⟨v i x, hv i x⟩
      map_add' := fun x y => Subtype.ext (map_add (v i) x y)
      map_smul' := fun a x => Subtype.ext (ha i a x) }
  have hw : Signed A E w := fun i j x y => Subtype.ext (hs i j x y)
  let F := lift A E w hw
  refine ⟨Z.val.comp (F.restrictScalars ℝ), fun a => ?_, fun i x => ?_⟩
  · exact congrArg Z.val (F.commutes a)
  · exact congrArg Z.val (lift_symbol A E w hw i x)

end GlobalResolutions.Kernel.CE
