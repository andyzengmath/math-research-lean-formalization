module

public import CohesiveK.HeartCategory
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Products, kernels and cokernels of horizontal maps

Horizontal injections and surjections in exact rows have the categorical
universal properties. The auxiliary vector-space splittings in the lifting
lemmas need no compatibility with the operators.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Rep

open CategoryTheory CategoryTheory.Limits Function

universe u v

variable {k : Type u} [Field k] {ι : Type v} {P : Set (FreeAlgebra k ι)}
  {X Y Z T : Rep P}

abbrev zeroObject (P : Set (FreeAlgebra k ι)) : Rep P where
  V := Fin 0 → k
  X := 0
  rel _ _ := Subsingleton.elim _ _

/-- Diagonal action on the product of two representations. -/
abbrev product (X Y : Rep P) : Rep P where
  V := X.V × Y.V
  X a := (X.X a).prodMap (Y.X a)
  rel r hr := by
    let T := fun a ↦ (X.X a).prodMap (Y.X a)
    have vanish (B : Rep P) (p : X.V × Y.V →ₗ[k] B.V)
        (h : ∀ i x, B.X i (p x) = p (T i x)) (x) :
        p (FreeAlgebra.lift k T r x) = 0 := by
      rw [← intertwine_eval h, B.rel r hr, LinearMap.zero_apply]
    apply LinearMap.ext
    intro x
    exact Prod.ext (vanish X (LinearMap.fst k _ _) (fun _ _ ↦ rfl) x)
      (vanish Y (LinearMap.snd k _ _) (fun _ _ ↦ rfl) x)

abbrev productFst (X Y : Rep P) : product X Y ⟶ X :=
  ⟨LinearMap.fst k _ _, fun _ _ ↦ rfl⟩

abbrev productSnd (X Y : Rep P) : product X Y ⟶ Y :=
  ⟨LinearMap.snd k _ _, fun _ _ ↦ rfl⟩

def productLimit (X Y : Rep P) :
    IsLimit (BinaryFan.mk (productFst X Y) (productSnd X Y)) :=
  BinaryFan.isLimitMk
    (fun s ↦ ⟨s.fst.val.prod s.snd.val, fun i x ↦
      Prod.ext (horizontal s.fst i x) (horizontal s.snd i x)⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (by
      intro s m l r
      apply arrow_ext
      intro x
      exact Prod.ext (congrArg (fun f ↦ f.val x) l) (congrArg (fun f ↦ f.val x) r))

theorem finiteProducts (P : Set (FreeAlgebra k ι)) : HasFiniteProducts (Rep P) := by
  have unique (Y : Rep P) : Subsingleton (Y ⟶ zeroObject P) :=
    ⟨fun _ _ ↦ arrow_ext fun _ ↦ Subsingleton.elim _ _⟩
  have := hasTerminal_of_unique (zeroObject P)
  have lim {X Y : Rep P} : HasLimit (pair X Y) := ⟨_, productLimit X Y⟩
  have := hasBinaryProducts_of_hasLimit_pair (Rep P)
  exact hasFiniteProducts_of_has_binary_and_terminal

variable {i : X ⟶ Y} {p : Y ⟶ Z}

theorem exact_comp (e : Exact i.val p.val) : i ≫ p = 0 :=
  (comp_zero_iff i p).mpr e.apply_apply_eq_zero

theorem kernel_lift (e : Exact i.val p.val) (inj : Injective i.val)
    (g : T ⟶ Y) (hg : g ≫ p = 0) : ∃ r : T ⟶ X, r ≫ i = g := by
  obtain ⟨r, hr, er⟩ := (horizontal i).lift inj (horizontal g) fun x ↦
    (e _).mp ((comp_zero_iff g p).mp hg x)
  exact ⟨⟨r, hr⟩, arrow_ext er⟩

/-- A horizontal injection with the correct image is a categorical kernel. -/
def kernelLimit (e : Exact i.val p.val) (inj : Injective i.val) :
    IsLimit (KernelFork.ofι i (exact_comp e)) := by
  have := mono_of_injective i inj
  exact KernelFork.IsLimit.ofι i (exact_comp e)
    (fun g hg ↦ (kernel_lift e inj g hg).choose)
    (fun g hg ↦ (kernel_lift e inj g hg).choose_spec)
    (fun g hg _ h ↦ (cancel_mono i).mp (h.trans (kernel_lift e inj g hg).choose_spec.symm))

theorem cokernel_desc (e : Exact i.val p.val) (surj : Surjective p.val)
    (g : Y ⟶ T) (hg : i ≫ g = 0) : ∃ r : Z ⟶ T, p ≫ r = g := by
  obtain ⟨r, hr, er⟩ := (horizontal p).descend surj (horizontal g) (by
    intro y hy
    obtain ⟨x, rfl⟩ := (e y).mp hy
    exact (comp_zero_iff i g).mp hg x)
  exact ⟨⟨r, hr⟩, arrow_ext er⟩

/-- A horizontal surjection with the correct kernel is a categorical cokernel. -/
def cokernelColimit (e : Exact i.val p.val) (surj : Surjective p.val) :
    IsColimit (CokernelCofork.ofπ p (exact_comp e)) := by
  have := epi_of_surjective p surj
  exact CokernelCofork.IsColimit.ofπ p (exact_comp e)
    (fun g hg ↦ (cokernel_desc e surj g hg).choose)
    (fun g hg ↦ (cokernel_desc e surj g hg).choose_spec)
    (fun g hg _ h ↦ (cancel_epi p).mp (h.trans (cokernel_desc e surj g hg).choose_spec.symm))

end CohesiveK.Rep
