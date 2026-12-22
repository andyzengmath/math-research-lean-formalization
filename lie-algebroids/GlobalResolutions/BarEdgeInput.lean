module

public import GlobalResolutions.BarEdgeKernel
public import GlobalResolutions.BarHomogeneous
public import GlobalResolutions.BarSums

@[expose] public section

/-!
# The marked input on an edge

In a contributing word only the zero-form can be differentiated. Its two
possible neighboring mergers have opposite signs after the forms-first
crossing and the shift of the prefix degree.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Edge

variable {k b : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem eval_smul_slot (l : List (ℝ → A)) (c : ℝ) (u : ℝ → A) (r : List (ℝ → A))
    {n : ℕ} (h : (l ++ (c • u) :: r).length = n) (h' : (l ++ u :: r).length = n) (t : Times n) :
    eval (l ++ (c • u) :: r) (t ∘ Fin.cast h) = c • eval (l ++ u :: r) (t ∘ Fin.cast h') := by
  induction l generalizing n with
  | nil =>
    subst n
    simp only [List.nil_append, eval_cons, Pi.smul_apply, smul_mul_assoc]
  | cons a l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [List.cons_append, List.length_cons, Nat.succ.injEq] at h h'
      simp only [List.cons_append, eval_cons, ← mul_smul_comm]
      exact congrArg (a (t 0) * ·) (ih h h' (t ∘ Fin.succ))

/-- Extract a real scalar from a single slot in the ordered product. -/
theorem integral_smul_slot (l : List (ℝ → A)) (c : ℝ) (u : ℝ → A) (r : List (ℝ → A)) :
    integral (l ++ (c • u) :: r) = c • integral (l ++ u :: r) := by
  have h : (l ++ (c • u) :: r).length = (l ++ u :: r).length := by simp
  rw [← integral_evalCast _ h, integral, ← MeasureTheory.integral_smul]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall
    (fun t => eval_smul_slot l c u r h rfl t))

private def slot (z : Position k b) (a : Fin (b + 1)) : Fin (blocks z.1).length :=
  ⟨z.2.val + a.val, by omega⟩

private theorem operand_eq (z : Position k b) (a : Fin (b + 1)) :
    z.change.operand a = input z.1 (slot z a) := by
  have h := getElem_congr z.operand_list (rfl : a.val = a.val)
    (by rw [List.length_ofFn]; exact a.isLt)
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop] at h
  simp only [labels, List.getElem_ofFn] at h
  exact h

private theorem degrees_eq (o : Operation) (z : Position k o.removed)
    (a : Fin (blocks z.1).length → Fin 2) (d : Fin (o.removed + 1)) :
    o.operandDegrees ⟨z, a⟩ d = a (slot z d) := by
  have h := getElem_congr (o.operandDegrees_list (p := 1) ⟨z, a⟩) (rfl : d.val = d.val)
    (by rw [List.length_ofFn]; exact d.isLt)
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn] at h
  exact h

private theorem remaining_one (z : Position k b) (a : Fin (blocks z.1).length → Fin 2)
    (ha : ∀ i, i.val < z.2.val ∨ z.2.val + (b + 1) ≤ i.val → a i = 1) :
    (z.assignments (Fin 2) (a, 1)).1 = fun _ => 1 := by
  funext i
  have h : (z.assignments (Fin 2) (a, 1)).1 i ∈ List.ofFn (z.assignments (Fin 2) (a, 1)).1 :=
    List.mem_ofFn.mpr ⟨i, rfl⟩
  rw [z.assignments_result, List.mem_append, List.mem_cons] at h
  rcases h with h | h | h
  · obtain ⟨j, hj, he⟩ := List.mem_take_iff_getElem.mp h
    rw [List.length_ofFn] at hj
    rw [List.getElem_ofFn] at he
    exact he.symm.trans (ha _ (Or.inl (lt_min_iff.mp hj).1))
  · exact h
  · obtain ⟨j, hj, he⟩ := List.mem_drop_iff_getElem.mp h
    rw [List.getElem_ofFn] at he
    exact he.symm.trans (ha _ (Or.inr (Nat.le_add_right _ _)))

private theorem extract_sign (p q : ℤ) (v : A) :
    (-1 : ℝ) ^ (p + q) • ((-1 : ℝ) ^ q • v) = (-1 : ℝ) ^ p • v := by
  rw [smul_smul, zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), mul_assoc, ← mul_zpow]
  simp

private theorem letters_replace (z : Position k b) (f : Input k → Forms E A 1)
    (g : Forms E A 1) (x : E) :
    letters z.result (z.change.replace f g) x =
      (letters z.1 f x).take z.2.val ++ factor g x ::
      (letters z.1 f x).drop (z.2.val + (b + 1)) := by
  have h := congrArg (List.map (fun u => factor u x)) (z.replace_list f g)
  simp only [List.map_append, List.map_cons, List.map_map, List.map_take, List.map_drop] at h
  exact h

/-- At a surviving operation, every resulting form degree is one. The bare
sign of the changed word cancels the bare sign in its edge kernel. -/
private theorem original_one (o : Operation) (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (z : Position k o.removed) (a : Fin (blocks z.1).length → Fin 2)
    (hd : o.formDegree (o.operandDegrees ⟨z, a⟩) = 1)
    (ha : ∀ i, i.val < z.2.val ∨ z.2.val + (o.removed + 1) ≤ i.val → a i = 1)
    (x : E) :
    o.original m f ⟨z, a⟩ x = (-1 : ℝ) ^ o.positionSign m z •
      integral ((letters z.1 f x).take z.2.val ++
        factor (o.piece m f z.change (o.operandDegrees ⟨z, a⟩)) x ::
        (letters z.1 f x).drop (z.2.val + (o.removed + 1))) := by
  have hpos : 0 < (blocks z.result).length := by
    have := z.length_result
    have := z.2.isLt
    omega
  rw [o.original_at _ _ _ 1 hd]
  change (-1 : ℝ) ^ o.sign m z.change •
    expanded (o.newDegrees m z.change)
      (o.pieceInputs m f z.change (o.operandDegrees ⟨z, a⟩))
      ⟨z.result, (z.assignments _ (a, 1)).1⟩ x = _
  rw [remaining_one z a ha, expanded_edge _ _ _ hpos, ← o.sign_eq m z,
    extract_sign, Operation.pieceInputs, letters_replace]

private theorem step_prefix (m : Fin k → ℤ) (j : Counts k) (i : Fin (blocks j).length) :
    prefixDegree m j (i.val + 1) =
      prefixDegree m j i.val + (inputDegree m (input j i) - 1) := by
  have hi : i.val < (labels j).length := by rw [labels_length]; exact i.isLt
  rw [prefixDegree, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  simp only [prefixDegree, labels, List.getElem_ofFn]
  cases input j i <;> simp [inputDegree]

private theorem letter_at (f : Input k → Forms E A 1) (j : Counts k)
    (i : Fin (blocks j).length) (x : E) :
    (letters j f x)[i.val]'(by rw [letters, List.length_map, labels_length]; exact i.isLt) =
      factor (f (input j i)) x := by
  simp only [letters, List.getElem_map, labels, List.getElem_ofFn]

private theorem preceding_wall (l r : List (ℝ → A)) (u v : ℝ → A) :
    mergeLeft (l ++ [v]) u r = integral (l ++ (v * u) :: r) := by
  rw [mergeLeft, dite_eq_right (by simp), List.dropLast_concat, List.getLast_append_singleton]

private theorem factor_one_zero (d : ℤ) (g h : Forms E A 1) (x : E) :
    factor (productPiece d g h (1, 0)) x = factor g x * value h x := by
  funext t
  exact productPiece_zero_right d g h 1 _ _

private theorem factor_zero_one (d : ℤ) (g h : Forms E A 1) (x : E) :
    factor (productPiece d g h (0, 1)) x = (-1 : ℝ) ^ d • (value g x * factor h x) := by
  funext t
  rw [factor, productPiece_zero_left]
  simp only [Fin.val_one, Nat.cast_one, mul_one]
  rfl

/-- A position in the pair sum is fixed by either end of the pair. Its
absent neighbor at a word boundary contributes zero. -/
private theorem sum_neighbor {M : Type*} [AddCommMonoid M] (n offset i : ℕ) (v : M)
    (h : ¬ (offset ≤ i ∧ i < n + offset) → v = 0) :
    (∑ b : Fin n, if b.val + offset = i then v else 0) = v := by
  by_cases h' : offset ≤ i ∧ i < n + offset
  · let b : Fin n := ⟨i - offset, by omega⟩
    have he (d : Fin n) : d.val + offset = i ↔ d = b := by
      rw [Fin.ext_iff]
      change d.val + offset = i ↔ d.val = i - offset
      omega
    simp [he]
  · simp [h h']

variable (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (a : Fin (blocks j).length → Fin 2) (i : Fin (blocks j).length)
    (hi : a i = 0) (ha : ∀ b, b ≠ i → a b = 1) (x : E)

open Operation (unary binary)

include hi ha in
private theorem unary_edge :
    unary.originalGroup m f ⟨j, a⟩ x = (-1 : ℝ) ^ (bare m + prefixDegree m j i.val + 1) •
      integral ((letters j f x).take i.val ++ factor (differentialPiece (f (input j i)) 0) x ::
        (letters j f x).drop (i.val + 1)) := by
  change (∑ b : Fin (blocks j).length, unary.original m f ⟨⟨j, b⟩, a⟩ x) = _
  rw [Fintype.sum_eq_single i]
  · let z : Position k unary.removed := ⟨j, i⟩
    have hd : unary.formDegree (unary.operandDegrees ⟨z, a⟩) = 1 := by
      rw [Operation.unary_formDegree, degrees_eq]
      change (a i).val + 1 = 1
      rw [hi]
      rfl
    rw [original_one unary m f z a hd]
    · rw [Operation.piece, operand_eq, degrees_eq, show slot z 0 = i from rfl, hi]
      rfl
    · intro d h
      apply ha
      change d.val < i.val ∨ i.val + 1 ≤ d.val at h
      omega
  · intro b hb
    apply congrFun (unary.original_above m f ⟨⟨j, b⟩, a⟩ _)
    rw [Operation.unary_formDegree, degrees_eq]
    change 1 < (a b).val + 1
    rw [ha b hb]
    decide

include hi ha in
private theorem preceding (b : Fin ((blocks j).length - 1)) (hb : b.val + 1 = i.val) :
    binary.original m f ⟨⟨j, b⟩, a⟩ x =
      (-1 : ℝ) ^ (bare m + prefixDegree m j i.val + 1) •
        mergeLeft ((letters j f x).take i.val) (value (f (input j i)) x)
          ((letters j f x).drop (i.val + 1)) := by
  let z : Position k binary.removed := ⟨j, b⟩
  let d : Fin (blocks j).length := ⟨b.val, by omega⟩
  have hd : d ≠ i := fun h => Nat.succ_ne_self b.val (hb.trans (congrArg Fin.val h).symm)
  have h₀ : slot z 0 = d := rfl
  have h₁ : slot z 1 = i := Fin.ext hb
  have hdeg : binary.formDegree (binary.operandDegrees ⟨z, a⟩) = 1 := by
    rw [Operation.binary_formDegree, degrees_eq, degrees_eq, h₀, h₁, ha d hd, hi]
    rfl
  -- Moving the prefix past d adds its total degree minus one.
  have hsign : binary.positionSign m z = bare m + prefixDegree m j i.val + 1 := by
    rw [Operation.positionSign, Operation.localSign, operand_eq, h₀,
      show i.val = d.val + 1 from hb.symm, step_prefix]
    change bare m + prefixDegree m j d.val + inputDegree m (input j d) = _
    omega
  rw [original_one binary m f z a hdeg]
  · rw [hsign, Operation.piece, operand_eq, operand_eq, degrees_eq, degrees_eq,
      h₀, h₁, ha d hd, hi, factor_one_zero]
    have hd' : d.val < (letters j f x).length := by
      rw [letters, List.length_map, labels_length]
      exact d.isLt
    rw [show i.val = d.val + 1 from hb.symm, List.take_succ_eq_append_getElem hd',
      letter_at, preceding_wall]
    rfl
  · intro v hv
    apply ha
    change v.val < b.val ∨ b.val + 2 ≤ v.val at hv
    omega

include hi ha in
private theorem following (b : Fin ((blocks j).length - 1)) (hb : b.val = i.val) :
    binary.original m f ⟨⟨j, b⟩, a⟩ x =
      (-1 : ℝ) ^ (bare m + prefixDegree m j i.val) •
        mergeRight ((letters j f x).take i.val) (value (f (input j i)) x)
          ((letters j f x).drop (i.val + 1)) := by
  let z : Position k binary.removed := ⟨j, b⟩
  let d : Fin (blocks j).length := ⟨b.val + 1, by omega⟩
  have hd : d ≠ i := fun h => Nat.succ_ne_self b.val ((congrArg Fin.val h).trans hb.symm)
  have h₀ : slot z 0 = i := Fin.ext hb
  have h₁ : slot z 1 = d := rfl
  have hdeg : binary.formDegree (binary.operandDegrees ⟨z, a⟩) = 1 := by
    rw [Operation.binary_formDegree, degrees_eq, degrees_eq, h₀, h₁, hi, ha d hd]
    rfl
  -- The zero-form crossing cancels the local binary sign.
  rw [original_one binary m f z a hdeg]
  · rw [Operation.positionSign, Operation.localSign, Operation.piece, operand_eq, operand_eq,
      degrees_eq, degrees_eq, h₀, h₁, hi, ha d hd, factor_zero_one,
      integral_smul_slot, extract_sign]
    have hd' : d.val < (letters j f x).length := by
      rw [letters, List.length_map, labels_length]
      exact d.isLt
    rw [← hb, List.drop_eq_getElem_cons hd', letter_at]
    rfl
  · intro v hv
    apply ha
    change v.val < b.val ∨ b.val + 2 ≤ v.val at hv
    omega

include hi ha in
private theorem binary_edge :
    let l := (letters j f x).take i.val
    let r := (letters j f x).drop (i.val + 1)
    let u := value (f (input j i)) x
    let p := bare m + prefixDegree m j i.val
    binary.originalGroup m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ (p + 1) • mergeLeft l u r + (-1 : ℝ) ^ p • mergeRight l u r := by
  intro l r u p
  let L := (-1 : ℝ) ^ (p + 1) • mergeLeft l u r
  let R := (-1 : ℝ) ^ p • mergeRight l u r
  have term (b : Fin ((blocks j).length - 1)) :
      binary.original m f ⟨⟨j, b⟩, a⟩ x =
        (if b.val + 1 = i.val then L else 0) + (if b.val = i.val then R else 0) := by
    by_cases h : b.val + 1 = i.val
    · rw [ite_eq_left h, ite_eq_right (show b.val ≠ i.val by omega), add_zero]
      exact preceding m f j a i hi ha x b h
    rw [ite_eq_right h, zero_add]
    by_cases h' : b.val = i.val
    · rw [ite_eq_left h']
      exact following m f j a i hi ha x b h'
    rw [ite_eq_right h']
    apply congrFun (binary.original_above m f ⟨⟨j, b⟩, a⟩ _)
    rw [Operation.binary_formDegree, degrees_eq, degrees_eq,
      ha _ (fun e => h' (congrArg Fin.val e)), ha _ (fun e => h (congrArg Fin.val e))]
    decide
  change (∑ b : Fin ((blocks j).length - 1), binary.original m f ⟨⟨j, b⟩, a⟩ x) = L + R
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_neighbor _ 1 i.val L ?_) (sum_neighbor _ 0 i.val R ?_)
  · intro hn
    have hzero : i.val = 0 := by omega
    simp [L, mergeLeft, l, hzero]
  · intro hn
    have hnil : r = [] := by
      rw [List.drop_eq_nil_iff, letters, List.length_map, labels_length]
      omega
    simp [R, hnil, mergeRight]

/-- At the unique function slot, the differential and preceding merger have
the same sign. The following merger has the opposite sign. -/
theorem inputWord_edge (m : Fin k → ℤ) (f : Input k → Forms E A 1)
    (j : Counts k) (a : Fin (blocks j).length → Fin 2) (i : Fin (blocks j).length)
    (hi : a i = 0) (ha : ∀ b, b ≠ i → a b = 1) (x : E) :
    let l := (letters j f x).take i.val
    let r := (letters j f x).drop (i.val + 1)
    let g := f (input j i)
    let u := value g x
    inputWord m f ⟨j, a⟩ x = (-1 : ℝ) ^ (bare m + prefixDegree m j i.val) •
      (integral (l ++ factor (differentialPiece g 0) x :: r) +
        mergeLeft l u r - mergeRight l u r) := by
  dsimp only
  rw [inputWord, unary_edge m f j a i hi ha, binary_edge m f j a i hi ha]
  simp only [zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one, neg_smul,
    sub_eq_add_neg, smul_neg, smul_add, neg_add_rev, neg_neg]
  ac_rfl

end GlobalResolutions.Kernel.Bar.Edge
