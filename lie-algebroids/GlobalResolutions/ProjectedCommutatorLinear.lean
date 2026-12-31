module

public import GlobalResolutions.ProjectedMapLinearity
public import GlobalResolutions.ProjectedProductLinearity

@[expose] public section

/-!
# Right linearity of the commutator
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {p l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {a b c : Fin (l + 1)} {m r : ℤ} {x : E}
    {P Q S U V W : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D F : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}

namespace Morphism

variable (h : Morphism obj grade a b m x P Q Φ)
    (hd : Operator obj grade a x P D) (hf : Operator obj grade b x Q F)
    (hq : Projection x Q) (sq : FramedSlot obj grade b b 0 Q x)

include h hd in
private theorem after_product (hu : SmoothSliceAt U x) (hfix : Fixed x Q U)
    (su : FramedSlot obj grade b c r U x) (hv : SmoothSliceAt V x) :
    EqOnSlice x (D (Φ (product r U V)))
      (product (m + r + 1) (D (Φ U)) V +
        (-1 : ℝ) ^ (m + r) • product (m + r) (Φ U) (differential V)) := by
  obtain ⟨hs, hleft⟩ := h.maps hu hfix
  obtain ⟨ht, hg⟩ := h.maps (hu.product hv r) (hfix.product V r)
  exact (hd.congr ht hg (h.linear hu hfix su hv)).trans
    (hd.leibniz hs hleft (h.degree hu hfix su) hv)

include h hf hq sq in
private theorem before_product (hu : SmoothSliceAt U x) (hfix : Fixed x Q U)
    (su : FramedSlot obj grade b c r U x) (hv : SmoothSliceAt V x) :
    EqOnSlice x (Φ (F (product r U V)))
      (product (m + (r + 1)) (Φ (F U)) V +
        (-1 : ℝ) ^ r • product (m + r) (Φ U) (differential V)) := by
  obtain ⟨hs, hleft⟩ := hf.maps hu hfix
  obtain ⟨ht, hg⟩ := hf.maps (hu.product hv r) (hfix.product V r)
  have he := h.congr ht hg (hf.leibniz hu hfix su hv)
  have hw := hu.product hv.differential r
  have hb := hfix.product (differential V) r
  have ha := h.map_add hq sq (hs.product hv (r + 1)) (hleft.product V (r + 1))
    (hw.smul ((-1 : ℝ) ^ r)) (hb.smul ((-1 : ℝ) ^ r))
  exact he.trans (ha.trans ((h.linear hs hleft (hf.degree hu hfix su) hv).add
    ((h.map_smul hq sq hw hb _).trans ((h.linear hu hfix su hv.differential).smul _))))

include h hd hf hq sq

/-- The terms differentiating the right factor carry equal signs before subtraction. -/
theorem commutator_linear (hu : SmoothSliceAt U x) (hfix : Fixed x Q U)
    (su : FramedSlot obj grade b c r U x) (hv : SmoothSliceAt V x) :
    EqOnSlice x (commutator m D Φ F (product r U V))
      (product (m + 1 + r) (commutator m D Φ F U) V) := by
  have he := (h.after_product hd hu hfix su hv).sub
    ((h.before_product hf hq sq hu hfix su hv).smul ((-1 : ℝ) ^ m))
  have hr : m + 1 + r = m + (r + 1) := by omega
  intro d t ht
  rw [commutator, he d t ht, commutator, product_sub_left, product_smul_left, hr,
    add_assoc m r 1, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) m r]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_add, smul_smul]
  abel

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
