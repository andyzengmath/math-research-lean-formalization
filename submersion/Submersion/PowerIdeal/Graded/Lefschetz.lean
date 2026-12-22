module

public import Submersion.PowerIdeal.Graded.GradedMap

/-!
# The surjective half and the critical kernel dimension

Complementary exponent triples give equal dimensions. A map across
the middle is therefore onto by injectivity, and factors through
every intervening homogeneous piece.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.PowerIdeal.Graded

open Module

variable {N d e k : ℕ}

def complement (h : d + e = 3*(N-1)) (x : Mono N d) : Mono N e := by
  obtain ⟨⟨a,b,c⟩,mem,deg⟩ := x
  change a < N ∧ b < N ∧ c < N at mem
  change a+b+c = d at deg
  refine ⟨⟨N-1-a, N-1-b, N-1-c⟩, ?_, ?_⟩
  · simp only [Inside]
    omega
  · simp only [Exponent.degree]
    omega

theorem twice (h : d+e = 3*(N-1)) (g : e+d = 3*(N-1)) (x : Mono N d) :
    complement g (complement h x) = x := by
  obtain ⟨⟨a,b,c⟩,mem,deg⟩ := x
  change a < N ∧ b < N ∧ c < N at mem
  apply mono_ext
  simp only [complement, id, Exponent.mk.injEq]
  omega

theorem equal_dim (h : d+e = 3*(N-1)) :
    finrank ℝ (Piece N d) = finrank ℝ (Piece N e) := by
  have g : e+d = 3*(N-1) := by omega
  let equiv : Mono N d ≃ Mono N e :=
    ⟨complement h, complement g, twice h g, twice g h⟩
  rw [piece_dim, piece_dim, Fintype.card_congr equiv]

private theorem across (h : 2*d+k = 3*(N-1)) (v : Coeff) :
    ∃ u, Agree N (d+k) (times k u) v := by
  have surj : Function.Surjective (lefschetz N d k) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (equal_dim (by omega))).mp
      (lefschetz_injective N d k h.le)
  obtain ⟨u, eq⟩ := surj (readPiece N (d+k) v)
  exact ⟨extend u, fun t ht e ↦ congrFun eq ⟨t, ht, e⟩⟩

theorem lefschetz_surjective (N d k : ℕ) (large : 3*(N-1) ≤ 2*d+k) :
    Function.Surjective (lefschetz N d k) := by
  intro v
  by_cases fit : d+k ≤ 3*(N-1)
  · let l := 3*(N-1)-(d+k)
    have h : 2*l + (d-l+k) = 3*(N-1) := by unfold l; omega
    obtain ⟨u, hu⟩ := across h (extend v)
    rw [show l+(d-l+k) = d+k by unfold l; omega, times_comp] at hu
    refine ⟨readPiece N d (times (d-l) u), ?_⟩
    rw [lefschetz_read]
    exact funext fun t ↦ (hu _ t.inside t.deg).trans (extend_at v t)
  · refine ⟨0, funext fun t ↦ ?_⟩
    obtain ⟨⟨a,b,c⟩,mem,deg⟩ := t
    change a < N ∧ b < N ∧ c < N at mem
    change a+b+c = d+k at deg
    omega

theorem low_injective (N d : ℕ) (hn : 2 ≤ N) (hd : d ≤ N-2) :
    Function.Injective (lefschetz N d N) :=
  lefschetz_injective N d N (by omega)

private def split (hn : 2 ≤ N) (x : Mono N (N-1)) : Fin N ⊕ Mono N (N-2) := by
  obtain ⟨⟨a,b,c⟩,mem,deg⟩ := x
  change a < N ∧ b < N ∧ c < N at mem
  change a+b+c = N-1 at deg
  by_cases h : a = 0
  · exact Sum.inl ⟨b, mem.2.1⟩
  · exact Sum.inr ⟨⟨a-1,b,c⟩, ⟨show a-1 < N by omega, mem.2⟩,
      by change a-1+b+c = N-2; omega⟩

private def merge (hn : 2 ≤ N) (x : Fin N ⊕ Mono N (N-2)) : Mono N (N-1) := by
  rcases x with ⟨b,h⟩ | ⟨⟨a,b,c⟩,mem,deg⟩
  · exact ⟨⟨0,b,N-1-b⟩, ⟨show 0 < N by omega,h,show N-1-b < N by omega⟩,
      by change 0+b+(N-1-b) = N-1; omega⟩
  · change a+b+c = N-2 at deg
    exact ⟨⟨a+1,b,c⟩, ⟨show a+1 < N by omega, mem.2⟩,
      by change a+1+b+c = N-1; omega⟩

theorem difference (hn : 2 ≤ N) :
    finrank ℝ (Piece N (N-1)) = N + finrank ℝ (Piece N (N-2)) := by
  let equiv : Mono N (N-1) ≃ Fin N ⊕ Mono N (N-2) :=
    { toFun := split hn
      invFun := merge hn
      left_inv := by
        rintro ⟨⟨a,b,c⟩,mem,deg⟩
        change a+b+c = N-1 at deg
        apply mono_ext
        by_cases h : a = 0
        · simp [split, merge, h, id]
          omega
        · simp [split, merge, h, id]
          omega
      right_inv := by
        rintro (⟨b,h⟩ | ⟨⟨a,b,c⟩,mem,deg⟩)
        · simp [split, merge, id]
        · simp [split, merge, id] }
  rw [piece_dim, piece_dim, Fintype.card_congr equiv, Fintype.card_sum, Fintype.card_fin]

theorem kernel_dimension {N : ℕ} (hn : 2 ≤ N) :
    finrank ℝ (LinearMap.ker (lefschetz N (N-1) N)) = N := by
  have h := (lefschetz N (N-1) N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (lefschetz_surjective _ _ _ (by omega)),
    finrank_top, difference hn,
    equal_dim (show N-1+N+(N-2) = 3*(N-1) by omega)] at h
  omega

end Submersion.PowerIdeal.Graded
