module

public import GlobalResolutions.FunctionLetters
public import GlobalResolutions.BarFaceSimplex
public import GlobalResolutions.BarOutputDegree

@[expose] public section

/-!
# The output terms for a word with a zero-form

Above dimension one every omitted face has positive dimension. A
nonzero cut must isolate the marked letter at an endpoint. The other
factor keeps the remaining letters in order on the whole simplex.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {k p d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem bare_single (m : Fin k → ℤ) (j : Counts k)
    (h : (blocks j).length = 1) : bare m = 0 := by
  rw [length_blocks] at h
  exact Finset.sum_eq_zero fun i _ => by rw [show i.val = 0 by omega, Nat.cast_zero, zero_mul]

theorem vertex_factor (e : Face p 0) (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (j : Counts k) (a : Fin (blocks j).length → Fin (p + 1)) (i : Fin (blocks j).length)
    (hj : (blocks j).length = 1) (hi : a i = 0) (x : E) :
    e.originalExpanded m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ bare m • f (input j i) 0 (x, vertex (e.vertices 0)) ![] := by
  have h0 : (⟨0, by omega⟩ : Fin (blocks j).length) = i := Fin.ext (by omega)
  have ha : a = degreeEmbedding e.dim_le _ (fun _ => 0) := by
    funext b
    rw [show b = i by omega, hi]
    rfl
  rw [ha, e.originalExpanded_embed, expanded_zero, word_zero]
  simp only [vertexTerm, dite_eq_left hj, h0, chi_unary m j hj, bare_single m j hj,
    Face.pull_vertex]

private theorem whole_factor (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (j : Counts k) (a : Fin (blocks j).length → Fin (p + 1)) (x : E) :
    (Face.whole p).originalExpanded m f ⟨j, a⟩ x = expanded m f ⟨j, a⟩ x := by
  have he := (Face.whole p).originalExpanded_embed m f j a
  simp only [Face.pull_whole] at he
  exact congrFun he x

/-- Identify the two faces before specializing either simplex dimension to zero. -/
theorem split_faces (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (r s : ℕ) (h : r + s = p) (u : Cut k)
    (a : Fin (blocks u.val.counts).length → Fin (p + 1)) (x : E)
    (l : Face p r) (b : Face p s) (hl : ∀ j, (l.vertices j).val = j.val)
    (hb : ∀ j, (b.vertices j).val = r + j.val) :
    originalCutAtSplit m f r s h ⟨u, a⟩ x = (-1 : ℝ) ^ cutSign m u.index r s •
      (l.originalExpanded (frontDegrees m u.index) (f ∘ frontInput u.index)
        ⟨u.pair.1.val, a ∘ u.frontPos⟩ x *
       b.originalExpanded (backDegrees m u.index) (f ∘ backInput u.index)
        ⟨u.pair.2.val, a ∘ u.backPos⟩ x) := by
  subst p
  have h₁ : l = Face.front r s := by
    cases l
    unfold Face.front
    congr 1
    ext j
    exact hl j
  have h₂ : b = Face.back r s := by
    cases b
    unfold Face.back
    congr 1
    ext j
    exact hb j
  rw [h₁, h₂]
  rfl

private theorem front_slot (m : Fin k → ℤ) (u : Cut k)
    (j : Fin (blocks u.pair.1.val).length) :
    slotDegree u.pair.1.val (frontDegrees m u.index) j =
      slotDegree u.val.counts m (u.frontPos j) := by
  rw [slotDegree_input, slotDegree_input, ← u.frontInput_original j]
  cases input u.pair.1.val j <;> rfl

private theorem back_slot (m : Fin k → ℤ) (u : Cut k)
    (j : Fin (blocks u.pair.2.val).length) :
    slotDegree u.pair.2.val (backDegrees m u.index) j =
      slotDegree u.val.counts m (u.backPos j) := by
  rw [slotDegree_input, slotDegree_input, ← u.backInput_original j]
  cases input u.pair.2.val j <;> rfl

theorem cut_letters (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (u : Cut k) (a : Fin (blocks u.val.counts).length → Fin (d + 2)) :
    letters (frontDegrees m u.index) (f ∘ frontInput u.index) u.pair.1.val (a ∘ u.frontPos) =
        (letters m f u.val.counts a).take u.val.start ∧
    letters (backDegrees m u.index) (f ∘ backInput u.index) u.pair.2.val (a ∘ u.backPos) =
        (letters m f u.val.counts a).drop u.val.start := by
  let w (j : Fin (blocks u.val.counts).length) : Letter E A d :=
    (slotDegree u.val.counts m j, a j, f (input u.val.counts j))
  have hs := u.ofFn_splice (w ∘ u.frontPos) (w ∘ u.backPos)
  rw [u.splice_original] at hs
  have hl : (List.ofFn (w ∘ u.frontPos)).length = u.val.start :=
    List.length_ofFn.trans u.length_front
  change _ = (List.ofFn w).take u.val.start ∧ _ = (List.ofFn w).drop u.val.start
  rw [hs, List.take_left' hl, List.drop_left' hl]
  constructor
  · apply congrArg List.ofFn
    funext j
    simp only [w, Function.comp_apply, front_slot m u, u.frontInput_original]
  · apply congrArg List.ofFn
    funext j
    simp only [w, Function.comp_apply, back_slot m u, u.backInput_original]

theorem front_degree (m : Fin k → ℤ) (u : Cut k) :
    outputDegree (frontDegrees m u.index) = 1 + prefixDegree m u.val.counts u.val.start := by
  rw [← outputDegree_eq (frontDegrees m u.index) u.pair.1.val, prefixDegree_eq_slots]
  congr 1
  refine Finset.sum_bij (fun j _ => u.frontPos j) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt.trans_eq u.length_front⟩
  · intro i _ j _ h
    exact Fin.ext (congrArg (@Fin.val (blocks u.val.counts).length) h)
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, h.trans_eq u.length_front.symm⟩, Finset.mem_univ _, rfl⟩
  · intro j _
    rw [front_slot]

theorem first_degree (m : Fin k → ℤ) (u : Cut k)
    (i : Fin (blocks u.val.counts).length) (h : u.val.start = 1) (h0 : i.val = 0) :
    outputDegree (frontDegrees m u.index) = inputDegree m (input u.val.counts i) := by
  rw [front_degree, h, prefixDegree_eq_slots,
    Finset.sum_eq_single_of_mem i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩) ?_]
  · rw [slotDegree_input]
    change 1 + (inputDegree m (input u.val.counts i) - 1) = _
    omega
  · intro b hb hbi
    have := (Finset.mem_filter.mp hb).2
    exact (hbi (Fin.ext (by omega))).elim

theorem cut_sign (m : Fin k → ℤ) (a : Fin (k + 1)) (r s : ℕ) (u v : A) :
    let t := outputDegree (frontDegrees m a)
    (-1 : ℝ) ^ cutSign m a r s •
        (((-1 : ℝ) ^ bare (frontDegrees m a) • u) *
         ((-1 : ℝ) ^ bare (backDegrees m a) • v)) =
      (-1 : ℝ) ^ (bare m + t + (t - r) * s) • (u * v) := by
  have hn : (-1 : ℝ) ≠ 0 := by simp
  dsimp only [cutSign]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ hn]
  congr 1
  simp only [neg_one_zpow_eq_ite, Int.even_iff]
  split_ifs <;> first | rfl | omega

private def initial (p : ℕ) : Face p 0 := ⟨Fin.castLEOrderEmb (by omega)⟩

private theorem first_vertex (p : ℕ) : vertex ((initial p).vertices 0) = 0 := by
  funext i
  exact ite_eq_right (not_lt.mpr (Fin.zero_le _))

private theorem last_vertex (p : ℕ) : vertex ((Face.back p 0).vertices 0) = 1 := by
  funext i
  exact ite_eq_left (show i.val < p from i.isLt)

/-- A function slot forces every positive-dimensional face term to vanish. -/
theorem fullFaceOriginal_zero (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)) (i : Fin (blocks j).length)
    (hd : 0 < d) (hi : a i = 0) (x : E) : fullFaceOriginal m f ⟨j, a⟩ x = 0 := by
  change (∑ b : Fin (d + 2), originalFaceTerm m f (b, ⟨j, a⟩) x) = _
  refine Finset.sum_eq_zero fun b _ => ?_
  by_contra hn
  have h := (originalFaceTerm_support m f (b, ⟨j, a⟩) hn).2.2
  rw [ite_eq_right hd.ne', List.count_eq_zero] at h
  exact h (List.mem_ofFn.mpr ⟨i, hi⟩)

private theorem split_support (m : Fin k → ℤ) (f : Input k → Forms E A p)
    (r s : ℕ) (h : r + s = p) (z : OriginalCutIndex p k) (x : E)
    (hn : originalCutAtSplit m f r s h z x ≠ 0) :
    (r = 0 → z.1.val.start = 1) ∧
    (s = 0 → z.1.val.start + 1 = (blocks z.1.val.counts).length) ∧
    (List.ofFn z.2).count 0 = (if r = 0 then 1 else 0) + (if s = 0 then 1 else 0) := by
  subst p
  exact (originalCutTerm_support r s m f z hn).2

/-- The two surviving candidate splits have different simplex dimensions
even for a two-letter word with just one interior gap. -/
private theorem cut_pair (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)) (i : Fin (blocks j).length)
    (hj : 1 < (blocks j).length) (hi : a i = 0) (x : E) :
    let first : Fin ((blocks j).length - 1) := ⟨0, by omega⟩
    let last : Fin ((blocks j).length - 1) := ⟨(blocks j).length - 2, by omega⟩
    cutOriginalGroup m f ⟨j, a⟩ x =
      originalCutAtSplit m f 0 (d + 1) (Nat.zero_add _) ⟨atCut j first, a⟩ x +
      originalCutAtSplit m f (d + 1) 0 rfl ⟨atCut j last, a⟩ x := by
  intro first last
  let L : Fin (d + 2) × Fin ((blocks j).length - 1) := (0, first)
  let R : Fin (d + 2) × Fin ((blocks j).length - 1) := (Fin.last (d + 1), last)
  let T (b : Fin (d + 2) × Fin ((blocks j).length - 1)) :=
    allCutTerm m f (b.1, ⟨atCut j b.2, a⟩) x
  have hne : L ≠ R := by
    intro h
    exact Nat.succ_ne_zero d (congrArg (fun z => z.1.val) h.symm)
  have hpair : cutOriginalGroup m f ⟨j, a⟩ x = T L + T R := by
    refine (Fintype.sum_prod_type T).symm.trans ?_
    rw [← Finset.sum_pair hne]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    rintro ⟨r, b⟩ _ hoff
    by_contra hn
    apply hoff
    rw [Finset.mem_insert, Finset.mem_singleton]
    have hs := split_support m f r.val (d + 1 - r.val) (by omega) ⟨atCut j b, a⟩ x hn
    by_cases h0 : r.val = 0
    · have hb : b.val + 1 = 1 := hs.1 h0
      exact Or.inl (Prod.ext (Fin.ext h0) (Fin.ext (Nat.succ.inj hb)))
    · have hlast : d + 1 - r.val = 0 := by
        by_contra hpos
        have hz := hs.2.2
        rw [ite_eq_right h0, ite_eq_right hpos, Nat.zero_add] at hz
        exact (List.count_eq_zero.mp hz) (List.mem_ofFn.mpr ⟨i, hi⟩)
      have hb : b.val + 1 + 1 = (blocks j).length := hs.2.1 hlast
      exact Or.inr (Prod.ext (Fin.ext (show r.val = d + 1 by omega))
        (Fin.ext (show b.val = (blocks j).length - 2 by omega)))
  rw [hpair]
  simp only [T, L, R, allCutTerm, Fin.val_zero, Fin.val_last, Nat.sub_zero, Nat.sub_self]

private theorem zero_slot (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)) (b : Fin (blocks j).length)
    (hb : a b = 0) (x : E) : expanded m f ⟨j, a⟩ x = 0 := by
  by_contra hn
  exact (expanded_support m f ⟨j, a⟩ hn).2.2 (Nat.succ_pos d) b hb

variable (S : List (Letter E A d) → E → A)
    (hexp : ∀ {k : ℕ} (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
      (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)),
      0 < (blocks j).length → ∀ x, expanded m f ⟨j, a⟩ x =
        (-1 : ℝ) ^ bare m • S (letters m f j a) x)

include hexp

section Extremes

variable (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (u : Cut k)
    (a : Fin (blocks u.val.counts).length → Fin (d + 2))
    (i : Fin (blocks u.val.counts).length) (hi : a i = 0)

include hi

/-- The first letter evaluates at the all-zero vertex. Its total degree
crosses the entire simplex degree of the back word. -/
private theorem first_cut (h : u.val.start = 1) (x : E) :
    let t := inputDegree m (input u.val.counts i)
    originalCutAtSplit m f 0 (d + 1) (Nat.zero_add _) ⟨u, a⟩ x =
      if i.val = 0 then
        (-1 : ℝ) ^ (bare m + t + t * ((d : ℤ) + 1)) •
          (f (input u.val.counts i) 0 (x, 0) ![] *
            S ((letters m f u.val.counts a).drop (i.val + 1)) x)
      else 0 := by
  dsimp only
  rw [split_faces m f 0 (d + 1) (Nat.zero_add _) u a x (initial _) (Face.whole _)
    (fun _ => rfl) (fun j => (Nat.zero_add j.val).symm), whole_factor]
  by_cases hz : i.val = 0
  · let b : Fin (blocks u.pair.1.val).length := ⟨0, u.pair.1.property⟩
    have he : u.frontPos b = i := Fin.ext hz.symm
    rw [ite_eq_left hz, vertex_factor _ _ _ _ _ b (u.length_front.trans h)
        (show (a ∘ u.frontPos) b = 0 by rw [Function.comp_apply, he, hi]),
      hexp _ _ _ _ u.pair.2.property, cut_sign, (cut_letters m f u a).2,
      Function.comp_apply, u.frontInput_original, he, first_vertex, first_degree m u i h hz]
    simp only [hz, h, Nat.cast_zero, Nat.cast_add, Nat.cast_one, sub_zero]
  · let b : Fin (blocks u.pair.2.val).length :=
      ⟨i.val - 1, by have := u.length_split; have := u.length_front; omega⟩
    have he : u.backPos b = i := Fin.ext (by rw [u.backPos_val]; dsimp [b]; omega)
    rw [ite_eq_right hz, zero_slot _ _ _ _ b
      (show (a ∘ u.backPos) b = 0 by rw [Function.comp_apply, he, hi]), mul_zero, smul_zero]

/-- The last letter evaluates at the all-one vertex. The prefix gives
the total degree of the front output after adding one. -/
private theorem last_cut (h : u.val.start + 1 = (blocks u.val.counts).length) (x : E) :
    originalCutAtSplit m f (d + 1) 0 rfl ⟨u, a⟩ x =
      if i.val + 1 = (blocks u.val.counts).length then
        (-1 : ℝ) ^ (bare m + 1 + prefixDegree m u.val.counts i.val) •
          (S ((letters m f u.val.counts a).take i.val) x *
            f (input u.val.counts i) 0 (x, 1) ![])
      else 0 := by
  rw [split_faces m f (d + 1) 0 rfl u a x (Face.whole _) (Face.back (d + 1) 0)
    (fun _ => rfl) (fun _ => rfl), whole_factor]
  by_cases hz : i.val + 1 = (blocks u.val.counts).length
  · let b : Fin (blocks u.pair.2.val).length := ⟨0, u.pair.2.property⟩
    have hs : u.val.start = i.val := by omega
    have he : u.backPos b = i := Fin.ext ((u.backPos_val b).trans hs)
    have hl : (blocks u.pair.2.val).length = 1 := by
      have := u.length_split
      have := u.length_front
      omega
    rw [ite_eq_left hz, vertex_factor _ _ _ _ _ b hl
        (show (a ∘ u.backPos) b = 0 by rw [Function.comp_apply, he, hi]),
      hexp _ _ _ _ u.pair.1.property, cut_sign, (cut_letters m f u a).1,
      Function.comp_apply, u.backInput_original, he, last_vertex, front_degree, hs]
    simp only [Nat.cast_zero, mul_zero, add_zero, add_assoc]
  · let b : Fin (blocks u.pair.1.val).length := ⟨i.val, by rw [u.length_front]; omega⟩
    have he : u.frontPos b = i := rfl
    rw [ite_eq_right hz, zero_slot _ _ _ _ b
      (show (a ∘ u.frontPos) b = 0 by rw [Function.comp_apply, he, hi]), zero_mul, smul_zero]

end Extremes

/-- Above dimension one a function in a word of length at least two contributes
only at an endpoint. The surviving factor uses the original order and degrees. -/
theorem outputWord_function (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)) (i : Fin (blocks j).length)
    (hd : 0 < d) (hj : 1 < (blocks j).length) (hi : a i = 0) (x : E) :
    let t := inputDegree m (input j i)
    let g := f (input j i) 0
    let w := letters m f j a
    outputWord m f ⟨j, a⟩ x =
      -((if i.val = 0 then
          (-1 : ℝ) ^ (bare m + t + t * ((d : ℤ) + 1)) •
            (g (x, 0) ![] * S (w.drop (i.val + 1)) x)
         else 0) +
        (if i.val + 1 = (blocks j).length then
          (-1 : ℝ) ^ (bare m + 1 + prefixDegree m j i.val) •
            (S (w.take i.val) x * g (x, 1) ![])
         else 0)) := by
  let first : Fin ((blocks j).length - 1) := ⟨0, by omega⟩
  let last : Fin ((blocks j).length - 1) := ⟨(blocks j).length - 2, by omega⟩
  have hl : (atCut j last).val.start + 1 = (blocks j).length := by
    change (blocks j).length - 2 + 1 + 1 = _
    omega
  dsimp only
  rw [outputWord, fullFaceOriginal_zero m f j a i hd hi x, zero_sub,
    cut_pair m f j a i hj hi x]
  exact congrArg Neg.neg (congrArg₂ (· + ·)
    (first_cut S hexp m f (atCut j first) a i hi rfl x)
    (last_cut S hexp m f (atCut j last) a i hi hl x))

end GlobalResolutions.Kernel.Bar.FunctionWord
