module

public import GlobalResolutions.FunctionJoins
public import GlobalResolutions.BarMarkedTime

@[expose] public section

/-!
# Input terms at a homogeneous function slot

Every operation disjoint from the chosen function leaves a zero-form
in the word. At the three remaining positions, retain the actual
differential and product pieces, including the forms-first crossing.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar.FunctionWord

variable {k b d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem pairs_ext {U V : Type*} {l r : List (U × V)}
    (h₁ : l.map Prod.fst = r.map Prod.fst) (h₂ : l.map Prod.snd = r.map Prod.snd) :
    l = r := by
  have h : l.unzip = r.unzip := by rw [List.unzip_eq_map, List.unzip_eq_map, h₁, h₂]
  rw [← List.zip_unzip l, h, List.zip_unzip]

private theorem letters_replace (z : Position k b) (m : Fin k → ℤ)
    (f : Input k → Forms E A (d + 1)) (a : Fin (blocks z.1).length → Fin (d + 2))
    (t : ℤ) (c : Fin (d + 2)) (g : Forms E A (d + 1)) :
    letters (z.change.degrees m t) (z.change.replace f g) z.result
        (z.assignments (Fin (d + 2)) (a, c)).1 =
      (letters m f z.1 a).take z.2.val ++ (t, c, g) ::
        (letters m f z.1 a).drop (z.2.val + (b + 1)) := by
  refine pairs_ext ?_ (pairs_ext ?_ ?_)
  · simpa only [letters, labels, List.map_ofFn, List.map_append, List.map_cons, List.map_take,
      List.map_drop, Function.comp_def, slotDegree_input, inputDegree] using z.replace_degrees m t
  · simpa only [letters, List.map_ofFn, List.map_append, List.map_cons, List.map_take,
      List.map_drop, Function.comp_def] using z.assignments_result a c
  · simpa only [letters, labels, List.map_ofFn, List.map_append, List.map_cons, List.map_take,
      List.map_drop, Function.comp_def] using z.replace_list f g

def slot (z : Position k b) (a : Fin (b + 1)) : Fin (blocks z.1).length :=
  ⟨z.2.val + a.val, by omega⟩

theorem operand_eq (z : Position k b) (a : Fin (b + 1)) :
    z.change.operand a = input z.1 (slot z a) := by
  have h := getElem_congr z.operand_list (rfl : a.val = a.val)
    (by rw [List.length_ofFn]; exact a.isLt)
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop] at h
  simp only [labels, List.getElem_ofFn] at h
  exact h

theorem degrees_eq (o : Operation) (z : Position k o.removed)
    (a : Fin (blocks z.1).length → Fin (d + 2)) (j : Fin (o.removed + 1)) :
    o.operandDegrees ⟨z, a⟩ j = a (slot z j) := by
  have h := getElem_congr (o.operandDegrees_list (p := d + 1) ⟨z, a⟩) (rfl : j.val = j.val)
    (by rw [List.length_ofFn]; exact j.isLt)
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, List.getElem_ofFn] at h
  exact h

private theorem step_prefix (m : Fin k → ℤ) (j : Counts k) (i : Fin (blocks j).length) :
    prefixDegree m j (i.val + 1) =
      prefixDegree m j i.val + (inputDegree m (input j i) - 1) := by
  have hi : i.val < (labels j).length := by rw [labels_length]; exact i.isLt
  rw [prefixDegree, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]
  simp only [prefixDegree, labels, List.getElem_ofFn]
  cases input j i <;> simp [inputDegree]

private theorem letter_at (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)) (i : Fin (blocks j).length) :
    (letters m f j a)[i.val]'(by rw [letters, List.length_ofFn]; exact i.isLt) =
      (inputDegree m (input j i), a i, f (input j i)) := by
  simp only [letters, List.getElem_ofFn, slotDegree_input, inputDegree]

private theorem extract_sign (p q : ℤ) (v : A) :
    (-1 : ℝ) ^ (p + q) • ((-1 : ℝ) ^ q • v) = (-1 : ℝ) ^ p • v := by
  rw [smul_smul, zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), mul_assoc, ← mul_zpow]
  simp

private theorem sum_neighbor {M : Type*} [AddCommMonoid M] (n offset i : ℕ) (v : M)
    (h : ¬ (offset ≤ i ∧ i < n + offset) → v = 0) :
    (∑ b : Fin n, if b.val + offset = i then v else 0) = v := by
  by_cases h' : offset ≤ i ∧ i < n + offset
  · let b : Fin n := ⟨i - offset, by omega⟩
    have he (s : Fin n) : s.val + offset = i ↔ s = b := by
      rw [Fin.ext_iff]
      change s.val + offset = i ↔ s.val = i - offset
      omega
    simp [he]
  · simp [h h']

variable (S : List (Letter E A d) → E → A)

private theorem preceding_append (l r : List (Letter E A d)) (v : Letter E A d)
    (t : ℤ) (g : Forms E A (d + 1)) (x : E) :
    preceding S (l ++ [v]) r t g x = S (l ++ mergeLeft v t g :: r) x := by
  rw [preceding, dite_eq_right (by simp), List.dropLast_concat, List.getLast_append_singleton]

variable (hexp : ∀ {k : ℕ} (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (j : Counts k) (a : Fin (blocks j).length → Fin (d + 2)),
    0 < (blocks j).length → ∀ x, expanded m f ⟨j, a⟩ x = (-1 : ℝ) ^ bare m • S (letters m f j a) x)

include hexp

/-- The changed word contributes its bare sign twice. -/
theorem changed_word (o : Operation) (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1))
    (z : Position k o.removed) (a : Fin (blocks z.1).length → Fin (d + 2))
    (c : Fin (d + 2)) (hc : o.formDegree (o.operandDegrees ⟨z, a⟩) = c.val) (x : E) :
    o.original m f ⟨z, a⟩ x = (-1 : ℝ) ^ o.positionSign m z •
      S ((letters m f z.1 a).take z.2.val ++
          (o.degree m z.change, c, o.piece m f z.change (o.operandDegrees ⟨z, a⟩)) ::
          (letters m f z.1 a).drop (z.2.val + (o.removed + 1))) x := by
  have hpos : 0 < (blocks z.result).length := by
    have := z.length_result
    have := z.2.isLt
    omega
  rw [o.original_at _ _ _ c hc]
  change (-1 : ℝ) ^ o.sign m z.change •
    expanded (o.newDegrees m z.change)
      (o.pieceInputs m f z.change (o.operandDegrees ⟨z, a⟩))
      ⟨z.result, (z.assignments _ (a, c)).1⟩ x = _
  rw [hexp _ _ _ _ hpos, ← o.sign_eq m z, extract_sign, Operation.pieceInputs,
    Operation.newDegrees, letters_replace]

open Operation (unary binary)

variable (m : Fin k → ℤ) (f : Input k → Forms E A (d + 1)) (j : Counts k)
    (a : Fin (blocks j).length → Fin (d + 2)) (i : Fin (blocks j).length)
    (hi : a i = 0) (x : E)

include hi

private theorem unary_function :
    unary.originalGroup m f ⟨j, a⟩ x = (-1 : ℝ) ^ (bare m + prefixDegree m j i.val + 1) •
      S ((letters m f j a).take i.val ++
          derived (inputDegree m (input j i)) (f (input j i)) ::
          (letters m f j a).drop (i.val + 1)) x := by
  change (∑ b : Fin (blocks j).length, unary.original m f ⟨⟨j, b⟩, a⟩ x) = _
  rw [Fintype.sum_eq_single i]
  · let z : Position k unary.removed := ⟨j, i⟩
    have hc : unary.formDegree (unary.operandDegrees ⟨z, a⟩) = (1 : Fin (d + 2)).val := by
      rw [Operation.unary_formDegree, degrees_eq, show slot z 0 = i from rfl, hi]
      simp
    rw [changed_word S hexp unary m f z a 1 hc, Operation.degree, Operation.piece,
      operand_eq, degrees_eq, show slot z 0 = i from rfl, hi]
    rfl
  · intro b hb
    apply Operation.original_zero_of_outside m f unary _ i hi
    change i.val < b.val ∨ b.val + 0 < i.val
    omega

private theorem preceding_term (b : Fin ((blocks j).length - 1)) (hb : b.val + 1 = i.val) :
    binary.original m f ⟨⟨j, b⟩, a⟩ x =
      (-1 : ℝ) ^ (bare m + prefixDegree m j i.val + 1) •
        preceding S ((letters m f j a).take i.val) ((letters m f j a).drop (i.val + 1))
          (inputDegree m (input j i)) (f (input j i)) x := by
  let z : Position k binary.removed := ⟨j, b⟩
  let v : Fin (blocks j).length := ⟨b.val, by omega⟩
  have h₀ : slot z 0 = v := rfl
  have h₁ : slot z 1 = i := Fin.ext hb
  have hc : binary.formDegree (binary.operandDegrees ⟨z, a⟩) = (a v).val := by
    rw [Operation.binary_formDegree, degrees_eq, degrees_eq, h₀, h₁, hi]
    rfl
  have hsign : binary.positionSign m z = bare m + prefixDegree m j i.val + 1 := by
    rw [Operation.positionSign, Operation.localSign, operand_eq, h₀,
      show i.val = v.val + 1 from hb.symm, step_prefix]
    change bare m + prefixDegree m j v.val + inputDegree m (input j v) = _
    omega
  have hv : v.val < (letters m f j a).length := by rw [letters, List.length_ofFn]; exact v.isLt
  rw [changed_word S hexp binary m f z a (a v) hc, hsign, Operation.degree, Operation.piece,
    operand_eq, operand_eq, degrees_eq, degrees_eq, h₀, h₁, hi,
    show i.val = v.val + 1 from hb.symm, List.take_succ_eq_append_getElem hv, letter_at,
    preceding_append]
  rfl

private theorem following_term (b : Fin ((blocks j).length - 1)) (hb : b.val = i.val) :
    binary.original m f ⟨⟨j, b⟩, a⟩ x =
      (-1 : ℝ) ^ (bare m + prefixDegree m j i.val + inputDegree m (input j i)) •
        following S ((letters m f j a).take i.val) ((letters m f j a).drop (i.val + 1))
          (inputDegree m (input j i)) (f (input j i)) x := by
  let z : Position k binary.removed := ⟨j, b⟩
  let v : Fin (blocks j).length := ⟨b.val + 1, by omega⟩
  have h₀ : slot z 0 = i := Fin.ext hb
  have h₁ : slot z 1 = v := rfl
  have hc : binary.formDegree (binary.operandDegrees ⟨z, a⟩) = (a v).val := by
    rw [Operation.binary_formDegree, degrees_eq, degrees_eq, h₀, h₁, hi,
      Fin.val_zero, Nat.zero_add]
  have hv : v.val < (letters m f j a).length := by rw [letters, List.length_ofFn]; exact v.isLt
  rw [changed_word S hexp binary m f z a (a v) hc, Operation.positionSign, Operation.localSign,
    Operation.degree, Operation.piece, operand_eq, operand_eq, degrees_eq, degrees_eq, h₀, h₁,
    hi, ← hb, List.drop_eq_getElem_cons hv, letter_at]
  rfl

private theorem binary_function :
    let w := letters m f j a
    let l := w.take i.val
    let r := w.drop (i.val + 1)
    let g := f (input j i)
    let t := inputDegree m (input j i)
    let p := bare m + prefixDegree m j i.val
    binary.originalGroup m f ⟨j, a⟩ x =
      (-1 : ℝ) ^ (p + 1) • preceding S l r t g x + (-1 : ℝ) ^ (p + t) • following S l r t g x := by
  intro w l r g t p
  let L := (-1 : ℝ) ^ (p + 1) • preceding S l r t g x
  let R := (-1 : ℝ) ^ (p + t) • following S l r t g x
  have term (b : Fin ((blocks j).length - 1)) :
      binary.original m f ⟨⟨j, b⟩, a⟩ x =
        (if b.val + 1 = i.val then L else 0) + (if b.val = i.val then R else 0) := by
    by_cases h : b.val + 1 = i.val
    · rw [ite_eq_left h, ite_eq_right (show b.val ≠ i.val by omega), add_zero]
      exact preceding_term S hexp m f j a i hi x b h
    rw [ite_eq_right h, zero_add]
    by_cases h' : b.val = i.val
    · rw [ite_eq_left h']
      exact following_term S hexp m f j a i hi x b h'
    rw [ite_eq_right h']
    apply Operation.original_zero_of_outside m f binary _ i hi
    change i.val < b.val ∨ b.val + 1 < i.val
    omega
  change (∑ b : Fin ((blocks j).length - 1), binary.original m f ⟨⟨j, b⟩, a⟩ x) = L + R
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_neighbor _ 1 i.val L ?_) (sum_neighbor _ 0 i.val R ?_)
  · intro hn
    have hzero : i.val = 0 := by omega
    simp [L, preceding, l, hzero]
  · intro hn
    have hnil : r = [] := by
      change (letters m f j a).drop (i.val + 1) = []
      rw [List.drop_eq_nil_iff, letters, List.length_ofFn]
      omega
    simp [R, hnil, following]

/-- At a zero-form, the preceding merger and differential share a sign.
The following merger carries the total degree of the function. -/
theorem inputWord_function :
    let w := letters m f j a
    let l := w.take i.val
    let r := w.drop (i.val + 1)
    let g := f (input j i)
    let t := inputDegree m (input j i)
    let p := bare m + prefixDegree m j i.val
    inputWord m f ⟨j, a⟩ x = (-1 : ℝ) ^ p •
      (S (l ++ derived t g :: r) x + preceding S l r t g x -
        (-1 : ℝ) ^ t • following S l r t g x) := by
  dsimp only
  rw [inputWord, unary_function S hexp m f j a i hi, binary_function S hexp m f j a i hi]
  simp only [zpow_add₀ (by simp : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one, neg_smul,
    sub_eq_add_neg, smul_neg, smul_add, neg_add, neg_neg, smul_smul]
  rw [add_assoc]

end GlobalResolutions.Kernel.Bar.FunctionWord
