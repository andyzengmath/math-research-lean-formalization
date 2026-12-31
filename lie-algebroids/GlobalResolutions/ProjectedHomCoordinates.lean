module

public import GlobalResolutions.ProjectedMapCoordinates
public import GlobalResolutions.ProjectedCommutatorMatrix

@[expose] public section

/-!
# The Hom differential in moving frames
-/

open scoped Matrix.Norms.Operator

namespace GlobalResolutions.Kernel.Bar.Projected

variable {R T : Type*} [NormedRing R] [NormedAlgebra ℝ R] {p : ℕ} {y : T}
    {A Y B A' Y' B' : Forms T R p}

theorem EqOnSlice.hom (ha : EqOnSlice y A A') (hy : EqOnSlice y Y Y') (hb : EqOnSlice y B B')
    (m : ℤ) :
    EqOnSlice y (homDifferential m A Y B) (homDifferential m A' Y' B') :=
  (hy.differential.add (ha.product hy 1)).sub ((hy.product hb m).smul _)

open FrameChange

variable {p k l : ℕ} {E n : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ} {path coord : Fin (k + 1) → Fin (l + 1)}
    {x : E} {P C B : Fin (k + 1) → Forms E (Matrix n n ℝ) p}
    {U : Forms E (Matrix n n ℝ) p}
    {Φ Ψ D G : Forms E (Matrix n n ℝ) p → Forms E (Matrix n n ℝ) p}
    {m r : ℤ} {a b c : Fin (k + 1)}
    (F : ImageFrame obj grade path coord P C B x)

include F

namespace Morphism

variable (h : Morphism obj grade (path a) (path b) m x (P a) (P b) Φ)

include h

/-- The right-hand side uses the connection matrices obtained by
differentiating the frame columns with the two original operators. -/
theorem coordinate_hom (hd : Operator obj grade (path a) x (P a) D)
    (hg : Operator obj grade (path b) x (P b) G) :
    EqOnSlice x (product 0 (B a) (commutator m D Φ G (C b)))
      (homDifferential m (product 0 (B a) (D (C a)))
        (product 0 (B a) (Φ (C b))) (product 0 (B b) (G (C b)))) := by
  obtain ⟨hu, hf⟩ := h.maps (F.columns.smooth b) (fixed_columns F b)
  have hs := h.degree (F.columns.smooth b) (fixed_columns F b) (F.columns.slot b)
  obtain ⟨hw, hk⟩ := hg.maps (F.columns.smooth b) (fixed_columns F b)
  have ht := covariant_coordinate F a hd hu hf hs
  have he := h.coordinate F hw hk
  rw [commutator, product_sub_right, product_smul_right]
  exact ht.sub (he.smul _)

end Morphism

end GlobalResolutions.Kernel.Bar.Projected
