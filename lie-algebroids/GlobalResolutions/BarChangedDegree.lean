module

public import GlobalResolutions.BarOperation

@[expose] public section

/-!
# Total degree of a changed bar word

The unary differential and the binary merger both add one to the sum
of suspended degrees. The unchanged prefix and suffix contribute the
same degrees before and after replacing the marked block.
-/

open GlobalResolutions.Kernel.Twist

namespace GlobalResolutions.Kernel.Bar.Operation

variable {k : ℕ} (o : Operation) (m : Fin k → ℤ)

private theorem outputDegree_labels (j : Counts k) :
    outputDegree m = 1 + (((labels j).map (inputDegree m)).map (· - 1)).sum := by
  rw [labels, List.map_ofFn, List.map_ofFn, List.sum_ofFn, ← outputDegree_eq m j]
  simp only [slotDegree_input, inputDegree, Function.comp_apply]

/-- The local operation has suspended degree one in both arities. -/
theorem degree_sub_one (c : Change k o.removed) :
    o.degree m c - 1 = (∑ i, (inputDegree m (c.operand i) - 1)) + 1 := by
  cases o with
  | unary =>
    erw [degree, Fin.sum_univ_one]
    rw [add_sub_cancel_right, sub_add_cancel]
    rfl
  | binary =>
    erw [degree, Fin.sum_univ_two]
    rw [add_assoc, sub_add_cancel, sub_add_eq_add_sub]
    rfl

/-- Read the operand degrees in their original positions. -/
theorem operand_degree (z : Position k o.removed) :
    o.degree m z.change - 1 =
      (((((labels z.1).drop z.2.val).take (o.removed + 1)).map (inputDegree m)).map
        (· - 1)).sum + 1 := by
  rw [← z.operand_list, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  exact o.degree_sub_one m _

theorem outputDegree_change (z : Position k o.removed) :
    outputDegree (o.newDegrees m z.change) = outputDegree m + 1 := by
  have split : labels z.1 = (labels z.1).take z.2.val ++
      (((labels z.1).drop z.2.val).take (o.removed + 1) ++
        (labels z.1).drop (z.2.val + (o.removed + 1))) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  rw [newDegrees, outputDegree_labels _ z.result, z.replace_degrees, outputDegree_labels m z.1]
  conv_rhs => rw [split]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  rw [o.operand_degree m z]
  omega

/-- Every change occurs in a word, even with all new insertion counts zero. -/
theorem outputDegree_new (c : Change k o.removed) :
    outputDegree (o.newDegrees m c) = outputDegree m + 1 := by
  obtain ⟨z, hz⟩ := (changeEquiv k o.removed).surjective ⟨c, 0⟩
  have hc : z.change = c := congrArg Sigma.fst hz
  rw [← hc]
  exact o.outputDegree_change m z

end GlobalResolutions.Kernel.Bar.Operation
