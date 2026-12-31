module

public import GlobalResolutions.CEDerivations

@[expose] public section

/-!
# Extension along a map of targets

Changing the target often gives a coefficient map already defined by
another construction. Its equality with the composite suffices for
transporting the evaluation data and the full dg law.
-/

open GlobalResolutions.Kernel.Balanced

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] [Algebra ℝ A] {E : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
variable {T : Type*} [Ring T] [Algebra ℝ T] {β : RingGrade T}
    {f : ScalarMap (RingGrade.base A) β}
    {U : Type*} [Ring U] [Algebra ℝ U] {γ : RingGrade U}
    {f' : ScalarMap (RingGrade.base A) γ}

namespace Values

variable (v : Values E f) (g : ScalarMap β γ) (hf : f' = g.comp f)

def along : Values E f' :=
  hf.symm ▸ v.post g

theorem along_value (i) (x : E i) :
    (v.along g hf).value i x = g.hom (v.value i x) := by
  subst f'
  rfl

theorem extend_along (hb : β.GradedComm) (hc : γ.GradedComm) :
    (v.along g hf).extend hc = g.comp (v.extend hb) := by
  subst f'
  exact (v.natural g hb hc).symm

theorem commutes_along (hb : β.GradedComm) (hc : γ.GradedComm)
    {D : Differential (grading A E)} {e : Differential β} {d : Differential γ}
    (h : (v.extend hb).Commutes D e) (hg : g.Commutes e d) :
    ((v.along g hf).extend hc).Commutes D d := by
  rw [v.extend_along g hf hb hc]
  intro z
  exact (congrArg g.hom (h z)).trans (hg _)

end Values

end GlobalResolutions.Kernel.CE
