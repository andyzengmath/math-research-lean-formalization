module

public import CohesiveK.GradedCriterion

/-!
# Good truncations of the coefficient complex

The truncation Fₙ is all of E below n, the cycles in degree n, and zero
above n. We restrict the full connection and construct strict inclusions
of consecutive terms of this finite filtration.
-/

@[expose] public section

noncomputable section

namespace CohesiveK.Bounded

open Function Module LinearMap

universe u v w

variable {k : Type u} [Field k] {ι : Type v} {J : Type w} {A : Positive k ι J}
  (E : Bounded A) (n : ℤ)

/-- The two constraints on the direct sum of the coefficient pieces of Fₙ. -/
def cutSpace : Submodule k E.V where
  carrier := {x | E.M.δ (E.M.proj n x) = 0 ∧ ∀ j : ℤ, n < j → E.M.proj j x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by rw [map_add, map_add, hx, hy, zero_add],
      fun j hj ↦ by rw [map_add, hx' j hj, hy' j hj, zero_add]⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    exact ⟨by rw [map_smul, map_smul, hx, smul_zero],
      fun j hj ↦ by rw [map_smul, hx' j hj, smul_zero]⟩

theorem cut_of_cycle : E.M.cycles n ≤ E.cutSpace n := by
  intro x hx
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [(E.M.projection n).map_id _ hx.1, mem_ker.mp hx.2]
  · rw [E.M.proj_on i _ _ hx.1, ite_eq_right hi.ne]

theorem cut_of_lower {i : ℤ} (h : i < n) : E.M.piece i ≤ E.cutSpace n := by
  intro x hx
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [E.M.proj_on _ _ _ hx, ite_eq_right h.ne, map_zero]
  · rw [E.M.proj_on _ _ _ hx, ite_eq_right (h.trans hj).ne]

theorem mem_cut {x : E.V} (hx : E.InCut n x) : x ∈ E.cutSpace n := by
  rcases hx with h | ⟨i, hi, h⟩
  · exact E.cut_of_cycle n h
  · exact E.cut_of_lower n hi h

theorem proj_inCut {x : E.V} (hx : x ∈ E.cutSpace n) (i : ℤ) :
    E.InCut n (E.M.proj i x) := by
  rcases lt_trichotomy i n with hi | rfl | hi
  · exact Or.inr ⟨i, hi, (E.M.projection i).map_mem _⟩
  · exact Or.inl ⟨(E.M.projection _).map_mem _, mem_ker.mpr hx.1⟩
  · rw [hx.2 i hi]
    exact Or.inl (zero_mem _)

/-- It suffices to check a linear condition on the homogeneous inputs. -/
theorem cut_le {U : Submodule k E.V} (h : ∀ x, E.InCut n x → x ∈ U) : E.cutSpace n ≤ U :=
  fun _ hx ↦ E.M.mem_of_proj fun i ↦ h _ (E.proj_inCut n hx i)

theorem cutSpace_mono : Monotone E.cutSpace := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  apply E.cut_le
  rintro x (hx | ⟨m, hm, hx⟩)
  · exact E.cut_of_lower j h hx.1
  · exact E.cut_of_lower j (hm.trans h) hx

theorem cut_bounded :
    ∃ a b : ℤ, a ≤ b ∧ E.cutSpace a = ⊥ ∧ E.cutSpace b = ⊤ := by
  let s := insert 0 E.M.support
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  have le : s.min' hs ≤ s.max' hs := s.min'_le _ (s.max'_mem hs)
  refine ⟨s.min' hs - 1, s.max' hs + 1, by omega, le_bot_iff.mp ?_, ?_⟩
  · have hz {i : ℤ} (hi : i < s.min' hs) : E.M.piece i = ⊥ :=
      E.M.bounded i fun h ↦ hi.not_ge (s.min'_le i (Finset.mem_insert_of_mem h))
    apply E.cut_le
    rintro x (hx | ⟨j, hj, hx⟩)
    · exact hz (show s.min' hs - 1 < s.min' hs by omega) ▸ hx.1
    · exact hz (show j < s.min' hs by omega) ▸ hx
  · apply E.M.spans
    intro i
    by_cases h : i ∈ E.M.support
    · have := s.le_max' i (Finset.mem_insert_of_mem h)
      exact E.cut_of_lower _ (by omega)
    · rw [E.M.bounded i h]
      exact bot_le

theorem cut_δ : E.cutSpace n ≤ (E.cutSpace n).comap E.M.δ := by
  apply E.cut_le
  rintro x (hx | ⟨i, hi, hx⟩)
  · exact show E.M.δ x ∈ E.cutSpace n by rw [mem_ker.mp hx.2]; exact zero_mem _
  · rcases (show i + 1 ≤ n by omega).eq_or_lt with rfl | h
    · exact E.cut_of_cycle _ ⟨E.M.δ_mem _ _ hx, E.M.δ_sq _⟩
    · exact E.cut_of_lower n h (E.M.δ_mem _ _ hx)

theorem cut_sign : E.cutSpace n ≤ (E.cutSpace n).comap E.M.sign := by
  apply E.cut_le
  intro x hx
  change E.M.sign x ∈ E.cutSpace n
  have h := E.mem_cut n hx
  rcases hx with hx | ⟨i, _, hx⟩
  · rw [E.M.sign_on _ _ hx.1]
    exact Submodule.smul_mem _ _ h
  · rw [E.M.sign_on _ _ hx]
    exact Submodule.smul_mem _ _ h

theorem cut_component (a : ι ⊕ J) :
    E.cutSpace n ≤ (E.cutSpace n).comap ((A.component a).comp E.θ) := by
  apply E.cut_le
  intro x hx
  apply E.mem_cut
  cases a with
  | inl i =>
    rcases hx with hx | ⟨j, hj, hx⟩
    · exact Or.inl (E.cut_one n hx i)
    · exact Or.inr ⟨j, hj, E.one_mem i j _ hx⟩
  | inr j => exact Or.inr (E.cut_higher n hx j)

/-- Restrict the grading, sign and differential to the truncation. -/
abbrev cutComplex : Cubic.Twist.Complexes k :=
  ⟨{ V := E.cutSpace n
     piece i := (E.M.piece i).comap (E.cutSpace n).subtype
     support := E.M.support
     bounded i hi := by
       apply le_bot_iff.mp
       intro x hx
       change x.val ∈ E.M.piece i at hx
       rw [E.M.bounded _ hi, Submodule.mem_bot] at hx
       rw [Submodule.mem_bot]
       exact Subtype.ext hx
     spans := by
       intro U hu
       apply Submodule.eq_top_iff'.mpr
       intro x
       have h : x.val ∈ U.map (E.cutSpace n).subtype := by
         apply E.M.mem_of_proj
         intro i
         exact ⟨⟨_, E.mem_cut n (E.proj_inCut n x.property i)⟩,
           hu i ((E.M.projection i).map_mem x.val), rfl⟩
       obtain ⟨y, hy, he⟩ := h
       exact (show y = x from Subtype.ext he) ▸ hy
     proj i := (E.M.proj i).restrict fun _ hx ↦ E.mem_cut n (E.proj_inCut n hx i)
     proj_on i j x hx := by
       apply Subtype.ext
       change E.M.proj i x.val = _
       rw [E.M.proj_on i j x.val hx]
       split <;> rfl
     sign := E.M.sign.restrict fun _ hx ↦ E.cut_sign n hx
     sign_on i x hx := Subtype.ext (E.M.sign_on i x.val hx)
     δ := E.M.δ.restrict fun _ hx ↦ E.cut_δ n hx
     X := 0
     Y := 0
     δ_mem i x hx := E.M.δ_mem i x.val hx
     X_mem _ _ _ := zero_mem _
     Y_mem _ _ _ := zero_mem _
     δ_sq x := Subtype.ext (E.M.δ_sq x.val)
     horizontal _ := map_zero _
     curvature _ := by simp }, rfl, rfl⟩

theorem cut_chain :
    Cubic.Twist.Strict (E.cutComplex n).val E.M (E.cutSpace n).subtype :=
  chain (C := E.cutComplex n) (D := E.C) (f := (E.cutSpace n).subtype)
    (fun _ _ hx ↦ hx) (fun _ ↦ rfl)

theorem cut_stable : Stable E (E.cutComplex n) (E.cutSpace n).subtype :=
  fun a x ↦ ⟨⟨_, E.cut_component n a x.property⟩, rfl⟩

/-- FₙE with its induced positive-form terms. -/
abbrev truncation : Bounded A :=
  let h := restrict_exists (C := E.cutComplex n) (E := E) (i := (E.cutSpace n).subtype)
    (E.cut_chain n) (E.cutSpace n).subtype_injective (E.cut_stable n)
  ⟨E.cutComplex n, h.choose, h.choose_spec.2.2, h.choose_spec.2.1⟩

theorem truncation_strict : Strict (E.truncation n) E (E.cutSpace n).subtype :=
  ⟨E.cut_chain n, (restrict_exists (C := E.cutComplex n) (E := E)
    (i := (E.cutSpace n).subtype) (E.cut_chain n) (E.cutSpace n).subtype_injective
    (E.cut_stable n)).choose_spec.1⟩

/-- The step Fₙ₋₁ → Fₙ is literally the inclusion of subspaces. -/
abbrev step : (E.truncation (n - 1)).V →ₗ[k] (E.truncation n).V :=
  Submodule.inclusion (E.cutSpace_mono (show n - 1 ≤ n by omega))

theorem step_injective : Injective (E.step n) := Submodule.inclusion_injective _

theorem step_strict : Strict (E.truncation (n - 1)) (E.truncation n) (E.step n) := by
  refine ⟨chain (C := E.cutComplex (n - 1)) (D := E.cutComplex n) (f := E.step n)
    (fun _ _ hx ↦ hx) (fun _ ↦ rfl), ?_⟩
  intro x
  apply A.map_injective (E.cutSpace n).subtype_injective
  rw [← (E.truncation_strict n).positive, ← rTensor_comp_apply]
  exact (E.truncation_strict (n - 1)).positive x

/-- The actual successive quotient Gₙ = Fₙ / Fₙ₋₁. -/
abbrev layer : Bounded A := quotient (E.step_strict n)

theorem layer_exact : ShortExact (E.truncation (n - 1)) (E.truncation n) (E.layer n) :=
  quotient_exact (E.step_strict n) (E.step_injective n)

end CohesiveK.Bounded
