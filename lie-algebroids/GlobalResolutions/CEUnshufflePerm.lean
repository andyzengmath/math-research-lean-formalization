module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.FinRange

@[expose] public section

/-!
# Positional cuts and unshuffle permutations

The two blocks list the original positions in increasing order. Either block may be
empty, and equal letters in distinct positions remain distinct choices.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {n : ℕ}

/-- The permutation preserves order within the first `k` entries and within the rest. -/
def IsUnshuffle (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : Prop :=
  ((List.ofFn σ).take k.val).Pairwise (· < ·) ∧
    ((List.ofFn σ).drop k.val).Pairwise (· < ·)

instance decidableIsUnshuffle (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Decidable (IsUnshuffle k σ) := by
  unfold IsUnshuffle
  infer_instance

/-- An unshuffle together with its first block size. -/
abbrev Unshuffle (n : ℕ) :=
  {p : Fin (n + 1) × Equiv.Perm (Fin n) // IsUnshuffle p.1 p.2}

/-- The original positions in the first block receive `true`. -/
def Unshuffle.cut (u : Unshuffle n) (i : Fin n) : Bool :=
  decide (i ∈ (List.ofFn u.val.2).take u.val.1.val)

private theorem Unshuffle.take_cut (u : Unshuffle n) :
    (List.ofFn u.val.2).take u.val.1.val = (List.finRange n).filter u.cut := by
  apply u.property.1.eq_of_mem_iff ((List.pairwise_lt_finRange n).filter _)
  intro i
  simp only [cut, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]

private theorem Unshuffle.drop_cut (u : Unshuffle n) :
    (List.ofFn u.val.2).drop u.val.1.val = (List.finRange n).filter (fun i => !u.cut i) := by
  have h : (List.ofFn u.val.2).Perm (List.finRange n) := u.val.2.ofFn_comp_perm id
  have hp := h.trans (List.filter_append_perm u.cut (List.finRange n)).symm
  rw [← List.take_append_drop u.val.1.val (List.ofFn u.val.2), u.take_cut] at hp
  exact ((List.perm_append_left_iff _).mp hp).eq_of_pairwise' u.property.2
    ((List.pairwise_lt_finRange n).filter _)

private theorem Unshuffle.size_cut (u : Unshuffle n) :
    u.val.1.val = ((List.finRange n).filter u.cut).length := by
  rw [← u.take_cut, List.length_take, List.length_ofFn,
    min_eq_left (Nat.le_of_lt_succ u.val.1.isLt)]

private theorem Unshuffle.cut_injective : Function.Injective (@Unshuffle.cut n) := by
  intro u v h
  apply Subtype.ext
  refine Prod.ext (Fin.ext ?_) ?_
  · rw [u.size_cut, v.size_cut, h]
  · apply Equiv.ext
    apply congrFun
    apply List.ofFn_injective
    rw [← List.take_append_drop u.val.1.val (List.ofFn u.val.2), u.take_cut, u.drop_cut,
      ← List.take_append_drop v.val.1.val (List.ofFn v.val.2), v.take_cut, v.drop_cut, h]

private theorem exists_perm_of_finRange {l : List (Fin n)} (h : l.Perm (List.finRange n)) :
    ∃ σ : Equiv.Perm (Fin n), List.ofFn σ = l := by
  have len : l.length = n := h.length_eq.trans List.length_finRange
  have all (i : Fin n) : i ∈ l := h.mem_iff.mpr (List.mem_finRange i)
  let e := (h.symm.nodup (List.nodup_finRange n)).getEquivOfForallMemList l all
  exact ⟨(finCongr len.symm).trans e, (List.ofFn_congr len l.get).symm.trans (List.ofFn_get l)⟩

private theorem Unshuffle.cut_surjective : Function.Surjective (@Unshuffle.cut n) := by
  intro c
  obtain ⟨σ, hσ⟩ := exists_perm_of_finRange (List.filter_append_perm c (List.finRange n))
  let k : Fin (n + 1) := ⟨((List.finRange n).filter c).length,
    Nat.lt_succ_of_le ((List.length_filter_le _ _).trans_eq List.length_finRange)⟩
  have h : IsUnshuffle k σ := by
    simp only [IsUnshuffle, k, hσ, List.take_append_length, List.drop_append_length]
    exact ⟨(List.pairwise_lt_finRange n).filter _, (List.pairwise_lt_finRange n).filter _⟩
  refine ⟨⟨(k, σ), h⟩, ?_⟩
  funext i
  simp only [cut, k, hσ, List.take_append_length, List.mem_filter, List.mem_finRange,
    true_and, Bool.decide_coe]

theorem Unshuffle.cut_bijective : Function.Bijective (@Unshuffle.cut n) :=
  ⟨Unshuffle.cut_injective, Unshuffle.cut_surjective⟩

/-- A Boolean choice at each position determines exactly one ordered pair of blocks. -/
def unshuffleEquiv (n : ℕ) : (Fin n → Bool) ≃ Unshuffle n :=
  (Equiv.ofBijective Unshuffle.cut Unshuffle.cut_bijective).symm

theorem unshuffleEquiv_cut (c : Fin n → Bool) : (unshuffleEquiv n c).cut = c :=
  (unshuffleEquiv n).symm_apply_apply c

theorem unshuffleEquiv_take (c : Fin n → Bool) :
    (List.ofFn (unshuffleEquiv n c).val.2).take (unshuffleEquiv n c).val.1.val =
      (List.finRange n).filter c := by
  rw [Unshuffle.take_cut, unshuffleEquiv_cut]

theorem unshuffleEquiv_drop (c : Fin n → Bool) :
    (List.ofFn (unshuffleEquiv n c).val.2).drop (unshuffleEquiv n c).val.1.val =
      (List.finRange n).filter (fun i => !c i) := by
  rw [Unshuffle.drop_cut, unshuffleEquiv_cut]

theorem unshuffleEquiv_size (c : Fin n → Bool) :
    (unshuffleEquiv n c).val.1.val = ((List.finRange n).filter c).length := by
  rw [Unshuffle.size_cut, unshuffleEquiv_cut]

end GlobalResolutions.Kernel.CE
