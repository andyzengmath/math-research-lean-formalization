module

public import GlobalResolutions.OrderedTransport
public import GlobalResolutions.TwistObject
public import GlobalResolutions.TransportInterval

@[expose] public section

/-!
# The object edge is inverse transport

In degree one every positive-length object word uses the one-form at every
position. The unit one-cochain supplies the empty word. The forward ODE
uses the original coordinate, while the ordered integrals use reversed times.
-/

open Set MeasureTheory
open GlobalResolutions.Cohesive
open GlobalResolutions.Kernel.Bar

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin 0 → ℤ) (f : Components (Input 0) E A 0) (x : E)

/-- The connection in the forward edge coordinate at the given parameter. -/
def edgeCoefficient (s : ℝ) : A :=
  f (.inl 0) 1 (x, fun _ => s) (fun _ => 1)

variable [CompleteSpace A]

open TimeShuffle in
/-- The term of length zero uses the identity on the edge. -/
theorem objectTerm_edge (n : ℕ) :
    objectTerm m f n x =
      Edge.integral (List.replicate n (fun t => edgeCoefficient f x (1 - t))) := by
  cases n with
  | zero => simp [objectTerm]
  | succ n =>
    let j : Fin 1 → ℕ := fun _ => n + 1
    let w : Fin (n + 1) → ℝ → A := fun _ t => edgeCoefficient f x (1 - t)
    have hw : List.ofFn w = List.replicate (n + 1) (fun t => edgeCoefficient f x (1 - t)) :=
      List.ofFn_const _ _
    change blockTerm m f j x = _
    rw [blockTerm, fullWord_edge _ _ _ (Nat.succ_pos n), ← hw, Edge.integral_ofFn]
    let V := fun t : Times (n + 1) => (List.ofFn fun b => w b (t b)).prod
    change (∫ v, V v.1 ∂measure (n + 1) 0) = ∫ t in ordered (n + 1), V t
    rw [measure, domain, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_fun_fst,
      measureReal_def, Measure.restrict_apply_univ, cube_volume, ENNReal.toReal_one, one_smul]

theorem summable_norm_objectTerm_edge (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1)) :
    Summable fun n => ‖objectTerm m f n x‖ := by
  simp only [objectTerm_edge]
  exact Edge.summable_norm_replicate
    (hK.comp (continuous_const.sub continuous_id).continuousOn
      fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)

theorem hasSum_objectTerm_edge (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1))
    {U : ℝ → A} (hU : TransportOn (Icc 0 1) (edgeCoefficient f x) U) :
    HasSum (fun n => objectTerm m f n x) (Ring.inverse (U 1)) := by
  simp only [objectTerm_edge]
  exact Edge.hasSum_transport hK hU

/-- The full value, in the direction from the final vertex to the initial one. -/
theorem objectValue_edge_inverse (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1))
    {U : ℝ → A} (hU : TransportOn (Icc 0 1) (edgeCoefficient f x) U) :
    objectValue m f x = Ring.inverse (U 1) := by
  have h := hasSum_objectTerm_edge m f x hK hU
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  rfl

/-- The coefficient determines transport on the entire interval. Both inverse
products use the actual sum of the object words and its identity term. -/
theorem objectValue_edge_transport (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1)) :
    ∃ U, TransportOn (Icc 0 1) (edgeCoefficient f x) U ∧
      objectValue m f x * U 1 = 1 ∧ U 1 * objectValue m f x = 1 := by
  obtain ⟨U, hU⟩ := exists_transport (left_mem_Icc.mpr zero_le_one) hK
  have hu := hU.invertible 1 (right_mem_Icc.mpr zero_le_one)
  rw [objectValue_edge_inverse m f x hK hU]
  exact ⟨U, hU, Ring.inverse_mul_cancel _ hu, Ring.mul_inverse_cancel _ hu⟩

theorem objectValue_edge_isUnit (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1)) :
    IsUnit (objectValue m f x) := by
  obtain ⟨U, _, hL, hR⟩ := objectValue_edge_transport m f x hK
  exact ⟨⟨_, U 1, hL, hR⟩, rfl⟩

/-- Reindex the nonempty part by its single insertion count at fixed parameter. -/
theorem objectValue_edge_eq (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1)) :
    objectValue m f x = 1 + taylor m f x := by
  let e := (Equiv.funUnique (Fin 1) ℕ).symm
  have htail := (summable_nat_add_iff 1).mpr (summable_norm_objectTerm_edge m f x hK).of_norm
  simp only [objectTerm] at htail
  have hsum : Summable (fun n : ℕ => blockTerm m f (fun _ => n) x) :=
    (summable_nat_add_iff 1).mp htail
  have hzero : blockTerm m f (fun _ => 0) x = 0 := by
    rw [blockTerm, fullWord, ite_eq_right (by decide)]
  rw [taylor, ← e.tsum_eq]
  change _ = 1 + ∑' n : ℕ, blockTerm m f (fun _ => n) x
  rw [hsum.tsum_eq_zero_add, hzero, zero_add]
  rfl

/-- Both products hold for any solution of the initial value problem. -/
theorem objectValue_edge_solution (hK : ContinuousOn (edgeCoefficient f x) (Icc 0 1))
    {V : ℝ → A} (hv : V 0 = 1)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt V (-(edgeCoefficient f x t * V t)) (Icc 0 1) t) :
    objectValue m f x * V 1 = 1 ∧ V 1 * objectValue m f x = 1 := by
  obtain ⟨U, hU, he⟩ := objectValue_edge_transport m f x hK
  rw [hU.unique (convex_Icc _ _) (left_mem_Icc.mpr zero_le_one) hv hd
    (right_mem_Icc.mpr zero_le_one)]
  exact he

end GlobalResolutions.Kernel.Twist
