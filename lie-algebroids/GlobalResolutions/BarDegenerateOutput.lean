module

public import GlobalResolutions.BarSimplexSeries
public import GlobalResolutions.BarTargetCochain
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# Homogeneous output terms on a degenerate simplex

Keep the insertion counts and form degrees fixed on all faces. The two
faces omitting a copy of the repeated vertex cancel in the coboundary.
Every simplex split has a degenerate factor in its cut product.
-/

open CategoryTheory
open scoped Simplicial
open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.SimplexMap

/-- Keep just the split of degrees r and s, including either vertex split. -/
theorem split_zero {p r s : ℕ} {A : Type*} [Ring A] (σ : SimplexMap p (r + s)) (hσ : ¬ StrictMono σ)
    {a b : Raw.Cochain (Δ[p] : SSet.{0}) A} (ha : a.Normalized) (hb : b.Normalized) :
    a.val r (σ.comp (Face.front r s).simplex) * b.val s (σ.comp (Face.back r s).simplex) = 0 := by
  let c : Raw.Cochain (Δ[p] : SSet.{0}) A := ⟨fun n =>
    if h : r + s = n then
      Prism.cochainProduct 0 AddMonoidHom.mul (a.val r) (b.val s) h
    else 0⟩
  have hc : c.Normalized := by
    intro n i τ
    dsimp only [c]
    split
    · rename_i h
      exact Prism.cochainProduct_normalized 0 AddMonoidHom.mul (a.val r) (b.val s) h
        (ha.component r) (hb.component s) i τ
    · rfl
  have hf : Prism.slice 0 r (by omega) σ = σ.comp (Face.front r s).simplex := by
    apply SSet.stdSimplex.ext
    intro j
    exact congrArg σ (Fin.ext (Nat.zero_add j.val))
  have hg : Prism.slice r s le_rfl σ = σ.comp (Face.back r s).simplex :=
    SSet.stdSimplex.ext _ _ (fun _ => rfl)
  have hv := σ.normalized_zero hσ hc
  dsimp only [c] at hv
  rw [dite_eq_left rfl] at hv
  simpa only [Prism.cochainProduct, zero_mul, koszul_zero, one_smul,
    AddMonoidHom.mul_apply, hf, hg] using hv

variable {p q r s k t : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- A single homogeneous word on all simplices. A degree larger than the
dimension of the evaluating simplex makes the corresponding form zero. -/
def degreeCochain (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (z : ExpansionIndex t k) (x : E) : Raw.Cochain (Δ[p] : SSet.{0}) A :=
  ⟨fun q (τ : SimplexMap p q) =>
    if h : ∀ i, (z.2 i).val ≤ q then
      expanded m (fun i => τ.pull (f i))
        ⟨z.1, fun i => ⟨(z.2 i).val, Nat.lt_succ_of_le (h i)⟩⟩ x
    else 0⟩

theorem degreeCochain_normalized (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (z : ExpansionIndex t k) (x : E) : (degreeCochain m f z x).Normalized := by
  intro n i τ
  have hd := (Δ[p] : SSet.{0}).σ_mem_degenerate i τ
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono] at hd
  dsimp only [degreeCochain]
  split
  · exact expanded_pull_zero _ hd m f _ x
  · rfl

theorem degreeCochain_comp_face (σ : SimplexMap p q) (m : Fin k → ℤ)
    (f : Input k → Forms E A p) (z : ExpansionIndex q k) (x : E) (e : Face q r) :
    (degreeCochain m f z x).val r (σ.comp e.simplex) =
      e.originalExpanded m (fun i => σ.pull (f i)) z x := by
  rcases z with ⟨j, a⟩
  simp only [degreeCochain, pull_comp, pull_face]
  split
  · rename_i h
    exact (congrFun (e.originalExpanded_embed m (fun i => σ.pull (f i)) j
      (fun i => ⟨(a i).val, Nat.lt_succ_of_le (h i)⟩)) x).symm
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (congrFun (e.originalExpanded_high m (fun i => σ.pull (f i)) j a i
      (lt_of_not_ge hi)) x).symm

theorem full_degreeCochain_val (σ : SimplexMap p q) (m : Fin k → ℤ)
    (f : Input k → Forms E A p) (z : ExpansionIndex q k) (x : E) :
    (Raw.full (degreeCochain m f z x)).val q σ =
      fullFaceOriginal m (fun i => σ.pull (f i)) z x := by
  cases q with
  | zero => simp [Raw.full, fullFaceOriginal, fullFaceTerm]
  | succ q =>
    simp only [Raw.full, fullFaceOriginal, fullFaceTerm, faceCount, originalFaceTerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have he : (Δ[p] : SSet.{0}).δ i σ = σ.comp (Face.omitVertex i).simplex :=
      SSet.stdSimplex.ext _ _ (fun _ => rfl)
    rw [he, degreeCochain_comp_face, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_pow,
      Int.cast_neg, Int.cast_one]

theorem fullFaceOriginal_pull_zero (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (z : ExpansionIndex q k) (x : E) :
    fullFaceOriginal m (fun i => σ.pull (f i)) z x = 0 := by
  rw [← σ.full_degreeCochain_val m f z x]
  exact σ.normalized_zero hσ (degreeCochain_normalized m f z x).full

theorem originalCutTerm_pull_zero (σ : SimplexMap p (r + s)) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (z : OriginalCutIndex (r + s) k) (x : E) :
    originalCutTerm r s m (fun i => σ.pull (f i)) z x = 0 := by
  have h := σ.split_zero (r := r) (s := s) hσ
    (degreeCochain_normalized (t := r + s) (frontDegrees m z.1.index) (f ∘ frontInput z.1.index)
      ⟨z.1.pair.1.val, z.2 ∘ z.1.frontPos⟩ x)
    (degreeCochain_normalized (t := r + s) (backDegrees m z.1.index) (f ∘ backInput z.1.index)
      ⟨z.1.pair.2.val, z.2 ∘ z.1.backPos⟩ x)
  rw [degreeCochain_comp_face, degreeCochain_comp_face] at h
  exact (congrArg (fun v : A => (-1 : ℝ) ^ cutSign m z.1.index r s • v) h).trans (smul_zero _)

theorem originalCutAtSplit_pull_zero (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (r s : ℕ) (h : r + s = q)
    (z : OriginalCutIndex q k) (x : E) :
    originalCutAtSplit m (fun i => σ.pull (f i)) r s h z x = 0 := by
  subst q
  exact σ.originalCutTerm_pull_zero (r := r) (s := s) hσ m f z x

theorem cutOriginalGroup_pull_zero (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (z : ExpansionIndex q k) (x : E) :
    cutOriginalGroup m (fun i => σ.pull (f i)) z x = 0 := by
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun i _ => ?_
  exact σ.originalCutAtSplit_pull_zero hσ m f r.val (q - r.val) (by omega)
    ⟨atCut z.1 i, z.2⟩ x

/-- The finite output vanishes at each original homogeneous assignment. -/
theorem outputWord_pull_zero (σ : SimplexMap p q) (hσ : ¬ StrictMono σ)
    (m : Fin k → ℤ) (f : Input k → Forms E A p) (z : ExpansionIndex q k) (x : E) :
    outputWord m (fun i => σ.pull (f i)) z x = 0 := by
  rw [outputWord, σ.fullFaceOriginal_pull_zero hσ m f z x,
    σ.cutOriginalGroup_pull_zero hσ m f z x, sub_zero]

end GlobalResolutions.Kernel.Bar.SimplexMap
