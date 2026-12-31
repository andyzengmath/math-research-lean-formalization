module

public import GlobalResolutions.CEBracketInputs
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section

/-!
# Multilinear maps in each arity

Updating one coordinate of a tuple replaces the corresponding letter in its list.
This identifies separate linearity in list contexts with multilinearity on finite tuples.
-/

open scoped DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

private theorem ofFn_update_slot {E : Type*} {n : ℕ} (m : Fin n → E) (i : Fin n) (x : E) :
    List.ofFn (Function.update m i x) =
      (List.ofFn m).take i.val ++ x :: (List.ofFn m).drop (i.val + 1) := by
  rw [List.ofFn_eq_map, (List.nodup_finRange n).map_update, ite_eq_left (List.mem_finRange i),
    List.idxOf_finRange, ← List.ofFn_eq_map, List.set_eq_take_append_cons_drop,
    List.length_ofFn, ite_eq_left i.isLt]

variable (G : ℕ → Type*) [∀ i, AddCommGroup (G i)] [∀ i, Module ℝ (G i)]

/-- A list operation is separately linear exactly when its restriction to each arity
is represented by a unique real multilinear map on the full direct sum. -/
theorem multilinearLaw_iff (l : List (⨁ i, G i) → ⨁ i, G i) :
    MultilinearLaw G l ↔
      ∀ n : ℕ, ∃! f : (Fin n → ⨁ i, G i) →ₘₗ[ℝ] (⨁ i, G i),
        ∀ x, f x = l (List.ofFn x) := by
  constructor
  · intro h n
    refine ⟨MultilinearMap.mk' (fun m => l (List.ofFn m)) ?_ ?_, fun _ => rfl, ?_⟩
    · intro m i x y
      simp only [ofFn_update_slot, h.add]
    · intro m i a x
      simp only [ofFn_update_slot, h.smul, RingHom.id_apply]
    · intro g hg
      exact MultilinearMap.ext hg
  · intro h
    have slot (v w : List (⨁ i, G i)) :
        ∃ F : (⨁ i, G i) →ₗ[ℝ] (⨁ i, G i), ∀ x, F x = l (v ++ x :: w) := by
      let u := v ++ 0 :: w
      let i : Fin u.length := ⟨v.length, by simp [u]⟩
      obtain ⟨f, hf, _⟩ := h u.length
      refine ⟨f.toLinearMap u.get i, fun x => ?_⟩
      rw [MultilinearMap.toLinearMap_apply, hf, ofFn_update_slot, List.ofFn_get]
      dsimp only [i, u]
      rw [List.take_left, List.drop_length_add_append]
      rfl
    constructor
    · intro v w x y
      obtain ⟨F, hF⟩ := slot v w
      simp only [← hF, map_add]
    · intro v w a x
      obtain ⟨F, hF⟩ := slot v w
      simp only [← hF, map_smul]

variable (f : ∀ n : ℕ, (Fin n → ⨁ i, G i) →ₘₗ[ℝ] (⨁ i, G i))

/-- Reading the operation indexed by list length recovers each prescribed map. -/
theorem multilinearFamily_ofFn {n : ℕ} (x : Fin n → ⨁ i, G i) :
    f (List.ofFn x).length (List.ofFn x).get = f n x :=
  congrArg (fun t : Σ n, Fin n → ⨁ i, G i => f t.1 t.2)
    (List.equivSigmaTuple.apply_symm_apply ⟨n, x⟩)

/-- Every family of real multilinear maps defines a separately linear list operation. -/
theorem multilinearLaw_of_family : MultilinearLaw G (fun w => f w.length w.get) := by
  refine (multilinearLaw_iff G _).mpr fun n =>
    ⟨f n, fun x => (multilinearFamily_ofFn G f x).symm, ?_⟩
  intro g hg
  exact MultilinearMap.ext fun x => (hg x).trans (multilinearFamily_ofFn G f x)

end GlobalResolutions.Kernel.CE
