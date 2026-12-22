module

public import GlobalResolutions.BarInput

@[expose] public section

/-!
# Signed input operations at a vertex

The vertex kernel can read only one letter, necessarily the replacement.
Its zero-form part vanishes for a differential. For a merger the entire
original word has two letters, which fixes the possible input arities.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {k : ℕ}
    (m : Fin k → ℤ) (f : Input k → Forms E A 0) (x : E)

theorem series_vertex_object (m : Fin 0 → ℤ) (f : Input 0 → Forms E A 0) (x : E) :
    series m f x = f (.inl 0) 0 (x, 0) ![] :=
  (hasSum_vertex_object m (fun i y => f i 0 (y, 0) ![]) x).tsum_eq

theorem series_vertex_unary (m : Fin 1 → ℤ) (f : Input 1 → Forms E A 0) (x : E) :
    series m f x = f (.inr 0) 0 (x, 0) ![] :=
  (hasSum_vertex_unary m (fun i y => f i 0 (y, 0) ![]) x).tsum_eq

theorem series_vertex_higher (hk : 2 ≤ k) : series m f x = 0 :=
  (hasSum_vertex_higher m (fun i y => f i 0 (y, 0) ![]) hk x).tsum_eq

namespace Operation

private theorem vertex_marked {n : ℕ} (d : Fin (n + 1) → ℤ)
    (g : Input (n + 1) → Forms E A 0) (a : Fin (n + 1)) :
    series d g x = if n = 0 then g (.inr a) 0 (x, 0) ![] else 0 := by
  cases n with
  | zero =>
    rw [Fin.eq_zero a, ite_eq_left rfl]
    exact series_vertex_unary d g x
  | succ n =>
    rw [ite_eq_right (by omega)]
    exact series_vertex_higher d g x (by omega)

private theorem vertex_change (o : Operation) (c : Change k o.removed) :
    series (o.newDegrees m c) (o.inputs m f c) x =
      if c.1.remaining = 0 then o.value m f c 0 (x, 0) ![] else 0 := by
  rw [vertex_marked x (o.newDegrees m c) (o.inputs m f c) c.2, inputs, Change.replace,
    Pattern.replace_at]

/-- In any arity, the differential has no output of form degree zero. -/
theorem unary_total_vertex : unary.total m f x = 0 := by
  rw [total]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [vertex_change]
  simp [value]

private theorem vertex_sign (o : Operation) (c : Change k o.removed) (h : c.1.remaining = 0) :
    o.sign m c = bare m + o.localSign m c := by
  have hp : c.before m = 0 := by
    unfold Change.before beforeDegree
    refine Finset.sum_eq_zero fun i hi => ?_
    have := (Finset.mem_filter.mp hi).2
    have ht := c.1.total
    omega
  have hb : bare (o.newDegrees m c) = 0 := by
    unfold bare
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : i.val < c.1.remaining + 1 := i.isLt
    simp [show i.val = 0 by omega]
  rw [sign, hp, hb, add_zero, add_zero]

private def pair (k : ℕ) (u v : Bool) (h : (List.ofFn ![u, v]).count true ≤ k) :
    Change k binary.removed :=
  ⟨⟨![u, v], h⟩, 0⟩

/-- The two flags record, from left to right, whether the operand is a morphism. -/
private def vertexPairs : (k : ℕ) → Finset (Change k binary.removed)
  | 0 => {pair 0 false false (by decide)}
  | 1 => {pair 1 false true (by decide), pair 1 true false (by decide)}
  | 2 => {pair 2 true true (by decide)}
  | _ + 3 => ∅

private theorem mem_vertexPairs (c : Change k binary.removed) (hc : c.1.remaining = 0) :
    c ∈ vertexPairs k := by
  have he : c.1.flags.count true = k := by
    have := c.1.total
    omega
  rcases c with ⟨⟨t, ht⟩, i⟩
  have hi : i = 0 := by
    apply Fin.ext
    rw [Fin.val_zero]
    dsimp only at hc
    omega
  subst i
  obtain ⟨⟨u, v⟩, h⟩ := (finTwoArrowEquiv Bool).symm.surjective t
  change ![u, v] = t at h
  subst t
  change (List.ofFn ![u, v]).count true = k at he
  cases u <;> cases v <;> simp [List.ofFn_succ] at he <;> subst k <;>
    simp only [vertexPairs, Finset.mem_singleton, Finset.mem_insert]
  · rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · rfl

private theorem binary_total_eq :
    binary.total m f x = ∑ c ∈ vertexPairs k,
      if c.1.remaining = 0 then
        (-1 : ℝ) ^ (bare m + inputDegree m (c.operand 0)) •
          (f (c.operand 0) 0 (x, 0) ![] * f (c.operand 1) 0 (x, 0) ![])
      else 0 := by
  rw [total, ← Finset.sum_subset (Finset.subset_univ (vertexPairs k)) ?_]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [vertex_change]
    split
    · rename_i h
      rw [vertex_sign m binary c h, localSign, value, product_zero_apply]
    · rw [smul_zero]
  · intro c _ hc
    rw [vertex_change, ite_eq_right (mt (mem_vertexPairs c) hc), smul_zero]

/-- Two structure letters give minus the square of the object differential. -/
theorem binary_total_vertex_object (m : Fin 0 → ℤ) (f : Input 0 → Forms E A 0) (x : E) :
    binary.total m f x = -(f (.inl 0) 0 (x, 0) ![] * f (.inl 0) 0 (x, 0) ![]) := by
  rw [binary_total_eq, vertexPairs, Finset.sum_singleton]
  change (-1 : ℝ) ^ (bare m + 1) •
    (f (.inl 0) 0 (x, 0) ![] * f (.inl 0) 0 (x, 0) ![]) = _
  simp [bare]

/-- Either the target or the source contributes its object differential. -/
theorem binary_total_vertex_unary (m : Fin 1 → ℤ) (f : Input 1 → Forms E A 0) (x : E) :
    binary.total m f x =
      -(f (.inl 1) 0 (x, 0) ![] * f (.inr 0) 0 (x, 0) ![]) +
        (-1 : ℝ) ^ m 0 • (f (.inr 0) 0 (x, 0) ![] * f (.inl 0) 0 (x, 0) ![]) := by
  have h : pair 1 false true (by decide) ≠ pair 1 true false (by decide) := by
    intro he
    exact Bool.false_ne_true (congrArg (fun c => c.1.val 0) he)
  rw [binary_total_eq, vertexPairs, Finset.sum_pair h]
  change (-1 : ℝ) ^ (bare m + 1) •
      (f (.inl 1) 0 (x, 0) ![] * f (.inr 0) 0 (x, 0) ![]) +
    (-1 : ℝ) ^ (bare m + m 0) • (f (.inr 0) 0 (x, 0) ![] * f (.inl 0) 0 (x, 0) ![]) = _
  simp [bare]

/-- With two morphisms the unsuspension and local signs give a single minus. -/
theorem binary_total_vertex_binary (m : Fin 2 → ℤ) (f : Input 2 → Forms E A 0) (x : E) :
    binary.total m f x = -(f (.inr 1) 0 (x, 0) ![] * f (.inr 0) 0 (x, 0) ![]) := by
  rw [binary_total_eq, vertexPairs, Finset.sum_singleton]
  change (-1 : ℝ) ^ (bare m + m 1) •
    (f (.inr 1) 0 (x, 0) ![] * f (.inr 0) 0 (x, 0) ![]) = _
  have h : Odd (bare m + m 1) := by
    refine ⟨m 1 - 1, ?_⟩
    simp [bare, Fin.sum_univ_two]
    omega
  rw [h.neg_one_zpow, neg_smul, one_smul]

theorem binary_total_vertex_higher (hk : 2 < k) : binary.total m f x = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ k from hk)
  rw [binary_total_eq, vertexPairs, Finset.sum_empty]

end Operation

end GlobalResolutions.Kernel.Bar
