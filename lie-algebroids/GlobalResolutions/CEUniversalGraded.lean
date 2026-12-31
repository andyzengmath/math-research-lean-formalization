module

public import GlobalResolutions.CEExtension

@[expose] public section

/-!
# Graded maps as coefficient maps with homogeneous evaluations
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    {f : ScalarMap (RingGrade.base A) β}

theorem data_ext {g : ScalarMap (RingGrade.base A) β}
    (v : Values E f) (w : Values E g) (h : f = g)
    (hv : ∀ i x, v.value i x = w.value i x) :
    (⟨f, v⟩ : Σ u, Values E u) = ⟨g, w⟩ := by
  subst g
  have hval : v.value = w.value := funext fun i => AddMonoidHom.ext (hv i)
  cases v
  cases w
  simp only at hval
  subst_vars
  rfl

variable (A E β)

def universal (hc : β.GradedComm) :
    ScalarMap (grading A E) β ≃ Σ u : ScalarMap (RingGrade.base A) β, Values E u where
  toFun F := ⟨F.comp (inclusion A E), restrict F⟩
  invFun w := w.2.extend hc
  left_inv F := extend_restrict F hc
  right_inv := by
    rintro ⟨u, v⟩
    exact data_ext _ _ (scalarMap_ext (v.extend_coeff hc)) (v.extend_symbol hc)

variable {A E β} {U : Type*} [Ring U] [Algebra ℝ U] {γ : RingGrade U}

/-- Postcomposition transports both the coefficient rule and homogeneity. -/
def Values.post (v : Values E f) (g : ScalarMap β γ) : Values E (g.comp f) where
  value i := g.hom.toLinearMap.toAddMonoidHom.comp (v.value i)
  coeff := by
    intro i a x
    change g.hom (v.value i (a • x)) = _
    rw [v.coeff, map_mul]
    rfl
  degree_mem i x := g.preserves (v.degree_mem i x)

theorem Values.natural (v : Values E f) (g : ScalarMap β γ)
    (hb : β.GradedComm) (hc : γ.GradedComm) :
    g.comp (v.extend hb) = (v.post g).extend hc := by
  apply ext
  · intro a
    rw [extend_coeff]
    exact congrArg g.hom (v.extend_coeff hb a)
  · intro i x
    rw [extend_symbol]
    exact congrArg g.hom (v.extend_symbol hb i x)

end GlobalResolutions.Kernel.CE
