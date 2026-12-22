module

public import GlobalResolutions.PolynomialFaces

@[expose] public section

/-!
# Polynomial forms at a vertex

A singleton face has one point and zero tangent space. Evaluation at the
point determines every zero-form, and every positive-degree form vanishes.
-/

noncomputable section

namespace GlobalResolutions.Poly

variable {ι : Type} [Fintype ι] {S : Finset ι} {i : ι}

theorem Tangent.eq_zero_of_singleton {v : ι → ℝ} (hv : Tangent {i} v) : v = 0 := by
  funext j
  by_cases h : j = i
  · subst j
    simpa using hv.sum
  · exact hv.2 j (by simpa using h)

instance form_singleton (i : ι) (p : ℕ) : Subsingleton (Form ({i} : Finset ι) (p + 1)) := by
  have hz (a : Form ({i} : Finset ι) (p + 1)) : a = 0 := by
    obtain ⟨α, rfl⟩ := trace_surjective _ _ a
    apply (trace_zero_iff _ _).mpr
    intro x _ v hv
    exact (α.val x).map_coord_zero 0 (hv 0).eq_zero_of_singleton
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

theorem form_univ_fin_one (p : ℕ) :
    Subsingleton (Form (Finset.univ : Finset (Fin 1)) (p + 1)) := by
  rw [Finset.univ_unique]
  infer_instance

variable [DecidableEq ι]

theorem Point.single (i : ι) (hi : i ∈ S) : Point S (Pi.single i 1) := by
  constructor
  · simp [Pi.single_apply]
  · intro j hj
    exact Pi.single_eq_of_ne (fun h : j = i => hj (h.symm ▸ hi)) _

theorem Point.eq_single_of_singleton {x : ι → ℝ} (hx : Point {i} x) : x = Pi.single i 1 := by
  funext j
  by_cases h : j = i
  · subst j
    simpa using hx.sum
  · rw [Pi.single_eq_of_ne h]
    exact hx.2 j (by simpa using h)

/-- Evaluate a zero-form at vertex `i` of the face. -/
def vertexEval (i : ι) (hi : i ∈ S) : Form S 0 →ₗ[ℝ] ℝ :=
  let e : Ambient ι 0 →ₗ[ℝ] ℝ :=
    { toFun := fun α => α.val (Pi.single i 1) Fin.elim0
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  (faceKernel S 0).liftQ e (by
    intro α hα
    change Vanishes S α.val at hα
    exact hα _ (Point.single i hi) Fin.elim0 (fun j => Fin.elim0 j))

@[simp] theorem vertexEval_trace (i : ι) (hi : i ∈ S) (α : Ambient ι 0) :
    vertexEval i hi (trace S 0 α) = α.val (Pi.single i 1) Fin.elim0 := rfl

@[simp] theorem vertexEval_one (i : ι) (hi : i ∈ S) :
    vertexEval i hi (trace S 0 (Ambient.one ι)) = 1 := rfl

theorem vertexEval_injective (i : ι) :
    Function.Injective (vertexEval i (Finset.mem_singleton_self i)) := by
  intro a b hab
  obtain ⟨α, rfl⟩ := trace_surjective _ _ a
  obtain ⟨β, rfl⟩ := trace_surjective _ _ b
  apply (trace_eq_iff _ _ _).mpr
  intro x hx v _
  rw [hx.eq_single_of_singleton, show v = Fin.elim0 from funext fun j => Fin.elim0 j]
  exact hab

theorem vertexEval_univ_injective (i : Fin 1) :
    Function.Injective (vertexEval i (Finset.mem_univ _)) := by
  suffices ∀ hi : i ∈ Finset.univ, Function.Injective (vertexEval i hi) from this _
  rw [univ_eq_singleton_of_card_one i (by simp)]
  exact fun _ => vertexEval_injective i

end GlobalResolutions.Poly
