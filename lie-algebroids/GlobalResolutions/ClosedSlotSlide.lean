module

public import GlobalResolutions.ClosedSlotEnds

@[expose] public section

/-!
# Moving a closed function through a Taylor word

Use a common graded frame on a family of simplices. The closedness and
flatness hypotheses refer only to the closed simplex at the given
parameter. All other morphisms may be arbitrary homogeneous inputs.
-/

open CategoryTheory
open scoped Simplicial Matrix.Norms.Operator
open GlobalResolutions.Kernel.Twist
open GlobalResolutions.Raw (matrixCoeff)

namespace GlobalResolutions.Kernel.Bar.FramedAt

open ClosedSlot

variable {p k l : ℕ} {n E : Type*} [Fintype n] [DecidableEq n]
    {obj : n → Fin (l + 1)} {grade : n → ℤ}
    {x : E}

section Endpoints

variable {path : Fin (k + 3) → Fin (l + 1)} {m : Fin (k + 2) → ℤ}
    {f : Input (k + 2) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x) (hflat : FlatAt f x)

include h hs hflat

/-- At the source the function is evaluated on the last vertex. -/
theorem closed_source_apply (hz : ZeroFormAt (f (.inr 0)) x) (hc : HomClosedAt m f 0 x)
    (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (pairSeries m f x 0).val q σ =
      (faceSeries (m ∘ Fin.succ) (fun i => f (Sum.map Fin.succ Fin.succ i)) x).val q σ *
        f (.inr 0) 0 (x, vertex (σ (Fin.last q))) ![] := by
  let _ := matrixCoeff ℝ grade
  rw [h.closed_source hs hflat hz hc, mul_atVertices]

/-- At the target, total degree zero removes the twist on the first factor. -/
theorem closed_target_apply (hm : m (Fin.last (k + 1)) = 0)
    (hz : ZeroFormAt (f (.inr (Fin.last (k + 1)))) x)
    (hc : HomClosedAt m f (Fin.last (k + 1)) x)
    (q : ℕ) (σ : (Δ[p] : SSet.{0}) _⦋q⦌) :
    (pairSeries m f x (Fin.last k)).val q σ =
      f (.inr (Fin.last (k + 1))) 0 (x, vertex (σ 0)) ![] *
        (faceSeries (m ∘ Fin.castSucc) (fun i => f (Sum.map Fin.castSucc Fin.castSucc i)) x).val
          q σ := by
  let _ := matrixCoeff ℝ grade
  rw [h.closed_target hs hflat hm hz hc, atVertices_mul _ _ (atVertices_grade h _ hm)]

end Endpoints

variable {path : Fin (k + 4) → Fin (l + 1)} {m : Fin (k + 3) → ℤ}
    {f : Input (k + 3) → Forms E (Matrix n n ℝ) p} (h : FramedAt obj grade path m f x)
    (hs : ∀ i, SmoothSliceAt (f i) x) (hflat : FlatAt f x)

include h hs hflat

/-- In a subword φ, g, ψ with g closed and of form degree zero,
the Taylor values after composing φg or gψ agree. The two input products
are graded. The equality holds in every total degree of g. -/
theorem closed_interior (i : Fin (k + 1))
    (hz : ZeroFormAt (f (.inr i.succ.castSucc)) x)
    (hc : HomClosedAt m f i.succ.castSucc x) :
    pairSeries m f x i.succ = pairSeries m f x i.castSucc := by
  let _ := matrixCoeff ℝ grade
  have he := h.cuts_eq_compositions hs hflat _ hz hc
  rw [properCuts_interior m i hz, composition_interior m f x i hz] at he
  have hc' := congrArg (koszul (i.val : ℤ) • ·) he.symm
  rw [smul_smul, koszul_sq, one_smul, smul_zero] at hc'
  exact (sub_eq_zero.mp hc').symm

end GlobalResolutions.Kernel.Bar.FramedAt
