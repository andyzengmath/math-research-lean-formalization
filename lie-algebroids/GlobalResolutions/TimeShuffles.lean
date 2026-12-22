module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-!
# Time coordinates in wedge shuffles

Time coordinates precede the cube coordinates. Each contributing factor starts
with its own time direction, so the remaining sum runs over the `d!` permutations
of the cube coordinates for any number of factors.
-/

namespace GlobalResolutions.Kernel.TimeShuffle

variable {N d : ℕ} {r : Fin N → ℕ}

/-- Match every argument of every factor with a distinct time or cube coordinate. -/
abbrev Assignment (r : Fin N → ℕ) (d : ℕ) :=
  (Σ i : Fin N, Fin (r i + 1)) ≃ Fin N ⊕ Fin d

/-- In a shuffle, the coordinates assigned to each factor occur in increasing order. -/
def Increasing (e : Assignment r d) : Prop :=
  ∀ i, StrictMono (fun j : Fin (r i + 1) => finSumFinEquiv (e ⟨i, j⟩))

/-- Each time coordinate must act on its own factor. -/
def Supports (e : Assignment r d) : Prop :=
  ∀ x i, e x = Sum.inl i → x.1 = i

variable (b : (Σ i : Fin N, Fin (r i)) ≃ Fin d)

/-- Place the time coordinate first in each factor and permute the remaining coordinates. -/
def attach (σ : Equiv.Perm (Fin d)) : Assignment r d where
  toFun x := Fin.cases (motive := fun _ => Fin N ⊕ Fin d) (Sum.inl x.1)
    (fun j => Sum.inr (σ (b ⟨x.1, j⟩))) x.2
  invFun := Sum.elim (fun i => ⟨i, 0⟩) fun y =>
    ⟨(b.symm (σ.symm y)).1, (b.symm (σ.symm y)).2.succ⟩
  left_inv := by
    rintro ⟨i, j⟩
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      simp only [Fin.cases_succ, Sum.elim_inr]
      rw [σ.symm_apply_apply, b.symm_apply_apply]
  right_inv := by
    rintro (i | j) <;> simp

@[simp] theorem attach_zero (σ : Equiv.Perm (Fin d)) (i : Fin N) :
    attach b σ ⟨i, 0⟩ = Sum.inl i := rfl

@[simp] theorem attach_succ (σ : Equiv.Perm (Fin d)) (i : Fin N) (j : Fin (r i)) :
    attach b σ ⟨i, j.succ⟩ = Sum.inr (σ (b ⟨i, j⟩)) := rfl

theorem attach_injective : Function.Injective (attach b) := by
  intro σ τ h
  apply Equiv.ext
  intro y
  obtain ⟨⟨i, j⟩, rfl⟩ := b.surjective y
  simpa using Equiv.congr_fun h ⟨i, j.succ⟩

/-- A time coordinate precedes every cube coordinate. If an increasing factor receives
its own time coordinate, that coordinate has to be the first one. -/
theorem time_first {e : Assignment r d} (hi : Increasing e) (hs : Supports e) (i : Fin N) :
    e ⟨i, 0⟩ = Sum.inl i := by
  obtain ⟨⟨a, k⟩, he⟩ := e.surjective (Sum.inl i)
  have hai : a = i := hs _ _ he
  subst a
  have hle := (hi i).monotone (Fin.zero_le k)
  change finSumFinEquiv (e ⟨i, 0⟩) ≤ finSumFinEquiv (e ⟨i, k⟩) at hle
  rw [he] at hle
  cases h0 : e ⟨i, 0⟩ with
  | inl j =>
    have hij : i = j := hs _ _ h0
    rw [hij]
  | inr j =>
    rw [h0, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hle
    change N + j.val ≤ i.val at hle
    exact False.elim (i.isLt.not_ge ((Nat.le_add_right N _).trans hle))

/-- Every supported shuffle is obtained from a permutation of the cube coordinates. -/
theorem exists_attach {e : Assignment r d} (hi : Increasing e) (hs : Supports e) :
    ∃ σ, attach b σ = e := by
  let a := attach b (Equiv.refl _)
  let p : Equiv.Perm (Fin N ⊕ Fin d) := a.symm.trans e
  have hp : Set.MapsTo p (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i, rfl⟩
    refine ⟨i, ?_⟩
    have h : a.symm (Sum.inl i) = ⟨i, 0⟩ := a.symm_apply_eq.mpr rfl
    exact ((congrArg e h).trans (time_first hi hs i)).symm
  obtain ⟨⟨τ, σ⟩, h⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hp
  refine ⟨σ, Equiv.ext ?_⟩
  rintro ⟨i, j⟩
  cases j using Fin.cases with
  | zero => exact (time_first hi hs i).symm
  | succ j =>
    calc
      _ = (Equiv.Perm.sumCongrHom _ _ (τ, σ)) (a ⟨i, j.succ⟩) := rfl
      _ = p (a ⟨i, j.succ⟩) := Equiv.congr_fun h _
      _ = e ⟨i, j.succ⟩ := congrArg e (a.symm_apply_apply _)

/-- Sum over the cube permutations whenever all nonzero terms are supported shuffles. -/
theorem sum_attach {M : Type*} [AddCommMonoid M] (φ : Assignment r d → M)
    (hφ : ∀ e, φ e ≠ 0 → Increasing e ∧ Supports e) :
    (∑ e, φ e) = ∑ σ : Equiv.Perm (Fin d), φ (attach b σ) := by
  symm
  refine Fintype.sum_of_injective (attach b) (attach_injective b) _ _ ?_ (fun _ => rfl)
  intro e he
  by_contra h
  exact he (exists_attach b (hφ e h).1 (hφ e h).2)

end GlobalResolutions.Kernel.TimeShuffle
