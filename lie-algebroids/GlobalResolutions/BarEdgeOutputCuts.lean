module

public import GlobalResolutions.BarEdgeKernel
public import GlobalResolutions.BarFaceSimplex
public import GlobalResolutions.BarOutputDegree

@[expose] public section

/-!
# The vertex factors at the two extreme cuts of an edge

For an edge split, the vertex side must consist of a single function.
The opposite side uses the one-form integral on the entire edge. The
last cut contributes the sign of the suspended prefix before the function.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Edge

variable {k : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem bare_of_single (m : Fin k → ℤ) (j : Counts k)
    (h : (blocks j).length = 1) : bare m = 0 := by
  rw [length_blocks] at h
  exact Finset.sum_eq_zero fun i _ => by rw [show i.val = 0 by omega, Nat.cast_zero, zero_mul]

/-- On a vertex the unary factor is the value of its zero-form. -/
theorem originalExpanded_endpoint (e : Face 1 0) (s : ℝ)
    (hs : vertex (e.vertices 0) = fun _ => 1 - s)
    (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (a : Fin (blocks j).length → Fin 2) (i : Fin (blocks j).length)
    (hj : (blocks j).length = 1) (hi : a i = 0) (x : E) :
    e.originalExpanded m f ⟨j, a⟩ x = (-1 : ℝ) ^ bare m • value (f (input j i)) x s := by
  have h0 : (⟨0, by omega⟩ : Fin (blocks j).length) = i := Fin.ext (by omega)
  have ha : a = degreeEmbedding e.dim_le _ (fun _ => 0) := by
    funext b
    rw [show b = i by omega, hi]
    rfl
  rw [ha, e.originalExpanded_embed, expanded_zero, word_zero]
  simp only [vertexTerm, dite_eq_left hj, h0, chi_unary m j hj, bare_of_single m j hj,
    Face.pull_vertex, hs]
  exact congrArg ((-1 : ℝ) ^ (0 : ℤ) • ·)
    (congrArg (fun v => f (input j i) 0 (x, fun _ => 1 - s) v)
      (Subsingleton.elim (![] : Fin 0 → Times 1) 0))

private theorem back_whole : Face.back 0 1 = Face.whole 1 := by
  unfold Face.back Face.whole
  congr 1
  ext i
  exact Nat.zero_add i.val

private theorem front_whole : Face.front 1 0 = Face.whole 1 := rfl

private theorem front_degree (m : Fin k → ℤ) (u : Cut k) :
    outputDegree (frontDegrees m u.index) = 1 + prefixDegree m u.val.counts u.val.start := by
  rw [outputDegree, prefixDegree_eq, List.count_nil, Nat.zero_add]
  congr 1
  change _ = beforeDegree m u.index.val
  refine Finset.sum_bij (fun i _ => ⟨i.val + u.index.val, by omega⟩) ?_ ?_ ?_ ?_
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_add_left _ _⟩
  · intro i _ j _ h
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
  · intro b hb
    have h := (Finset.mem_filter.mp hb).2
    exact ⟨⟨b.val - u.index.val, by omega⟩, Finset.mem_univ _, Fin.ext (Nat.sub_add_cancel h)⟩
  · intro _ _
    rfl

private theorem cut_sign (p q : ℕ) (m : Fin k → ℤ) (a : Fin (k + 1)) (u v : A) :
    let t := outputDegree (frontDegrees m a)
    (-1 : ℝ) ^ cutSign m a p q •
        (((-1 : ℝ) ^ bare (frontDegrees m a) • u) *
         ((-1 : ℝ) ^ bare (backDegrees m a) • v)) =
      (-1 : ℝ) ^ (bare m + t + (t - p) * q) • (u * v) := by
  have hn : (-1 : ℝ) ≠ 0 := by simp
  dsimp only [cutSign]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ hn]
  congr 1
  simp only [neg_one_zpow_eq_ite, Int.even_iff]
  split_ifs <;> first | rfl | omega

private theorem front_letters (u : Cut k) (f : Input k → Forms E A 1) (x : E) :
    letters u.pair.1.val (f ∘ frontInput u.index) x =
      (letters u.val.counts f x).take u.val.start := by
  rw [letters, letters, ← List.map_take, ← u.front_labels, List.map_map]
  rfl

private theorem back_letters (u : Cut k) (f : Input k → Forms E A 1) (x : E) :
    letters u.pair.2.val (f ∘ backInput u.index) x =
      (letters u.val.counts f x).drop u.val.start := by
  rw [letters, letters, ← List.map_drop, ← u.back_labels, List.map_map]
  rfl

private theorem whole_expanded (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (hj : 0 < (blocks j).length) (a : Fin (blocks j).length → Fin 2)
    (ha : ∀ i, a i = 1) (x : E) :
    (Face.whole 1).originalExpanded m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ bare m • integral (letters j f x) := by
  have he : a = degreeEmbedding (Face.whole 1).dim_le _ (fun _ => 1) := funext ha
  rw [he, Face.originalExpanded_embed]
  simp only [Face.pull_whole]
  exact expanded_edge m f j hj x

variable (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (u : Cut k) (a : Fin (blocks u.val.counts).length → Fin 2)
    (i : Fin (blocks u.val.counts).length) (hi : a i = 0) (ha : ∀ b, b ≠ i → a b = 1)

include hi ha

/-- For the split (0,1) the first letter evaluates at vertex zero. -/
theorem originalCut_first (h : u.val.start = 1) (x : E) :
    originalCutTerm 0 1 m f ⟨u, a⟩ x =
      if i.val = 0 then
        (-1 : ℝ) ^ (bare m + prefixDegree m u.val.counts i.val) •
          (value (f (input u.val.counts i)) x 1 *
            integral ((letters u.val.counts f x).drop (i.val + 1)))
      else 0 := by
  let b : Fin (blocks u.pair.1.val).length := ⟨0, u.pair.1.property⟩
  have hb : (u.frontPos b).val = 0 := rfl
  rw [originalCutTerm]
  by_cases hz : i.val = 0
  · have he : u.frontPos b = i := Fin.ext (hb.trans hz.symm)
    have hv : vertex ((Face.front 0 1).vertices 0) = (fun _ => 1 - (1 : ℝ)) := by
      funext t
      rw [Fin.eq_zero t]
      simp [vertex, show (Face.front 0 1).vertices 0 = 0 from rfl]
    have ho (y : Fin (blocks u.pair.2.val).length) : (a ∘ u.backPos) y = 1 := by
      apply ha
      have := u.backPos_val y
      omega
    rw [ite_eq_left hz, originalExpanded_endpoint _ 1 hv _ _ _ _ b (u.length_front.trans h)
      (show (a ∘ u.frontPos) b = 0 by rw [Function.comp_apply, he, hi]),
      back_whole, whole_expanded _ _ _ u.pair.2.property _ ho, cut_sign,
      back_letters, Function.comp_apply, u.frontInput_original, he]
    simp only [hz, h, prefixDegree, List.take_zero, List.map_nil, List.sum_nil,
      Nat.cast_zero, Nat.cast_one, sub_zero, mul_one, add_zero]
    congr 1
    simp only [neg_one_zpow_eq_ite, Int.even_iff]
    split_ifs <;> first | rfl | omega
  · have hg : 0 < ((a ∘ u.frontPos) b).val := by
      rw [Function.comp_apply, ha _ (by omega)]
      exact Nat.zero_lt_one
    rw [ite_eq_right hz, Face.originalExpanded_high _ _ _ _ _ b hg]
    simp

/-- For the split (1,0) the last letter evaluates at vertex one. The
binary sign contributes a minus before the cut sum is subtracted. -/
theorem originalCut_last (h : u.val.start + 1 = (blocks u.val.counts).length) (x : E) :
    originalCutTerm 1 0 m f ⟨u, a⟩ x =
      if i.val + 1 = (blocks u.val.counts).length then
        -((-1 : ℝ) ^ (bare m + prefixDegree m u.val.counts i.val) •
          (integral ((letters u.val.counts f x).take i.val) *
            value (f (input u.val.counts i)) x 0))
      else 0 := by
  let b : Fin (blocks u.pair.2.val).length := ⟨0, u.pair.2.property⟩
  have hb : (u.backPos b).val = u.val.start := u.backPos_val b
  rw [originalCutTerm]
  by_cases hz : i.val + 1 = (blocks u.val.counts).length
  · have hs : u.val.start = i.val := by omega
    have he : u.backPos b = i := Fin.ext (hb.trans hs)
    have hv : vertex ((Face.back 1 0).vertices 0) = (fun _ => 1 - (0 : ℝ)) := by
      funext t
      rw [Fin.eq_zero t]
      simp [vertex, show (Face.back 1 0).vertices 0 = 1 from rfl]
    have hl : (blocks u.pair.2.val).length = 1 := by
      have := u.length_split
      have := u.length_front
      omega
    have ho (y : Fin (blocks u.pair.1.val).length) : (a ∘ u.frontPos) y = 1 := by
      apply ha
      have := u.length_front
      have := u.frontPos_val y
      omega
    rw [ite_eq_left hz, originalExpanded_endpoint _ 0 hv _ _ _ _ b hl
      (show (a ∘ u.backPos) b = 0 by rw [Function.comp_apply, he, hi]),
      front_whole, whole_expanded _ _ _ u.pair.1.property _ ho, cut_sign,
      front_letters, Function.comp_apply, u.backInput_original, he, front_degree, hs]
    simp only [Nat.cast_zero, mul_zero, add_zero, ← neg_smul]
    congr 1
    simp only [neg_one_zpow_eq_ite, Int.even_iff]
    split_ifs <;> first | omega | simp
  · have hg : 0 < ((a ∘ u.backPos) b).val := by
      rw [Function.comp_apply, ha _ (by omega)]
      exact Nat.zero_lt_one
    rw [ite_eq_right hz, Face.originalExpanded_high _ _ _ _ _ b hg]
    simp

end GlobalResolutions.Kernel.Bar.Edge
