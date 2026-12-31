module

public import GlobalResolutions.CEValues

@[expose] public section

/-!
# Extension and uniqueness on the full graded algebra
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    {f : ScalarMap (RingGrade.base A) β}

def Values.extend (v : Values E f) (hc : β.GradedComm) : ScalarMap (grading A E) β where
  hom := v.toHom hc
  preserves := fun hx => v.preserves hc hx

@[simp] theorem Values.extend_coeff (v : Values E f) (hc : β.GradedComm) (a : A) :
    (v.extend hc).hom (algebraMap A (Split A E) a) = f.hom a :=
  v.toHom_coeff hc a

@[simp] theorem Values.extend_symbol (v : Values E f) (hc : β.GradedComm) (i) (x : E i) :
    (v.extend hc).hom (symbol A E i x) = v.value i x :=
  v.toHom_symbol hc i x

theorem scalarMap_ext {R : Type*} [Ring R] [Algebra ℝ R] {γ : RingGrade R}
    {F G : ScalarMap γ β} (h : ∀ x, F.hom x = G.hom x) : F = G := by
  cases F
  cases G
  congr 1
  exact AlgHom.ext h

theorem ext {F G : ScalarMap (grading A E) β}
    (hf : ∀ a, F.hom (algebraMap A (Split A E) a) = G.hom (algebraMap A (Split A E) a))
    (hv : ∀ i x, F.hom (symbol A E i x) = G.hom (symbol A E i x)) : F = G := by
  apply scalarMap_ext
  intro z
  induction z using induction A E with
  | coeff a => exact hf a
  | gen i x => exact hv i x
  | mul _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

theorem existsUnique (v : Values E f) (hc : β.GradedComm) :
    ∃! F : ScalarMap (grading A E) β,
      (∀ a, F.hom (algebraMap A (Split A E) a) = f.hom a) ∧
      (∀ i x, F.hom (symbol A E i x) = v.value i x) := by
  refine ⟨v.extend hc, ⟨v.extend_coeff hc, v.extend_symbol hc⟩, ?_⟩
  rintro F ⟨hf, hv⟩
  exact ext (fun a => (hf a).trans (v.extend_coeff hc a).symm)
    (fun i x => (hv i x).trans (v.extend_symbol hc i x).symm)

/-- Extract the data with their actual coefficient map. -/
def restrict (F : ScalarMap (grading A E) β) : Values E (F.comp (inclusion A E)) where
  value i := F.hom.toLinearMap.toAddMonoidHom.comp (symbol A E i).toAddMonoidHom
  coeff := by
    intro i a x
    change F.hom (symbol A E i (a • x)) = _
    rw [map_smul, Algebra.smul_def, map_mul]
    rfl
  degree_mem i x := F.preserves (symbol_mem A E i x)

theorem extend_restrict (F : ScalarMap (grading A E) β) (hc : β.GradedComm) :
    (restrict F).extend hc = F :=
  ext ((restrict F).extend_coeff hc) ((restrict F).extend_symbol hc)

end GlobalResolutions.Kernel.CE
