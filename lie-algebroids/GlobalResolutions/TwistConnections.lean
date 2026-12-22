module

public import GlobalResolutions.TwistTaylor

@[expose] public section

/-!
# Grouping by the number of ordinary connections

The history fiber is finite, without any bound on the insertion counts
imposed in advance. In the history formulation the count uses exactly the
degree-one structure forms, independent of all matrix entries.
-/

noncomputable section

namespace GlobalResolutions.Kernel.Twist

variable {d k : ℕ}

/-- Count just the structure slots of form degree one in an actual history. -/
def connectionCount (h : History d k) : ℕ :=
  (Finset.univ.filter fun i => isMap (blocks h.1) i = false ∧ (h.2.val i).val = 0).card

theorem MarkedWord.connections_eq {I : Type*} {special : I → Bool}
    (w : MarkedWord I special d k) :
    w.connections =
      (Finset.univ.filter fun i => special (w.slot i).1 = false ∧ (w.slot i).2.val = 0).card := by
  have he : (Finset.univ.filter fun i =>
      special (w.slot i).1 = false ∧ (w.slot i).2.val = 0) =
      Finset.univ \ (w.higher ∪ w.marks) := by
    ext i
    cases hi : special (w.slot i).1 <;> simp [higher, marks, hi]
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_union_of_disjoint w.disjoint, w.marks_card]
  rfl

theorem connectionCount_eq (h : History d k) :
    connectionCount h = h.word.connections := by
  rw [MarkedWord.connections_eq]
  simp only [connectionCount, History.word, distinguished_input]
  rfl

/-- The bijection of histories and words respects the connection count. -/
def connectionEquiv (d : ℕ) (m : Fin k → ℤ) (n : ℕ) :
    {h : History d k // connectionCount h = n} ≃
      ↥(((histories d m).series (.inl 0)).words n) :=
  ((historyEquiv d m).subtypeEquiv
    (q := fun b => b.1 = n) fun h => by rw [connectionCount_eq]; rfl).trans
    (Equiv.sigmaSubtype n)

theorem finite_connections (d k n : ℕ) :
    Finite {h : History d k // connectionCount h = n} :=
  Finite.of_equiv _ (connectionEquiv d (fun _ : Fin k => 0) n).symm

variable {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (m : Fin k → ℤ) (f : Components (Input k) E A d)

/-- The group in (9.9), formed directly from the homogeneous summands. -/
def connectionGroup (n : ℕ) (x : E) : A :=
  ∑' h : {h : History d k // connectionCount h = n}, term m f h.val x

private theorem selected_fiber {A : Type*} {β : ℕ → Type*} (u : (Σ n, β n) → A) (n : ℕ)
    (b : {s : Σ n, β n // s.1 = n}) :
    u ⟨n, Equiv.sigmaSubtype n b⟩ = u b.val := by
  rcases b with ⟨⟨i, v⟩, e⟩
  change i = n at e
  subst n
  rfl

theorem connectionGroup_eq (n : ℕ) :
    connectionGroup m f n =
      ((histories d m).series (.inl 0)).group (coefficient (positiveForm f)) n := by
  let S := (histories d m).series (.inl 0)
  let g := coefficient (positiveForm f)
  funext x
  change (∑' h : {h : History d k // connectionCount h = n}, term m f h.val x) =
    S.group g n x
  rw [S.group_eq_sum]
  have e := (connectionEquiv d m n).tsum_eq (fun b => S.selected g ⟨n, b⟩ x)
  refine Eq.trans ?_ (e.trans (tsum_fintype _))
  apply tsum_congr
  intro h
  rw [term_eq_selected]
  exact (selected_fiber (fun b => S.selected g b x) n
    ⟨historyEquiv d m h.val, (connectionCount_eq h.val).symm.trans h.property⟩).symm

end GlobalResolutions.Kernel.Twist
