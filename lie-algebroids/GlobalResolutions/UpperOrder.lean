module

public import GlobalResolutions.UpperClock
public import GlobalResolutions.UpperParts

@[expose] public section

/-!
# The two ordered factors of a cut

The front clock sends the unit interval to [c,1] and the back clock
to [0,c]. Both preserve order, so the cross comparisons are automatic.
-/

open Set

namespace GlobalResolutions.Kernel.Upper

variable {l r a b : ℕ} {c : ℝ}

theorem strictMono_frontTime (hc : c ∈ Ioo (0 : ℝ) 1) : StrictMono (frontTime c) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (sub_pos.mpr hc.2)) c

theorem strictMono_backTime (hc : c ∈ Ioo (0 : ℝ) 1) : StrictMono (backTime c) :=
  fun _ _ h => mul_lt_mul_of_pos_left h hc.1

private theorem front_mem (hc : c ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    frontTime c s ∈ Icc c 1 ↔ s ∈ Icc (0 : ℝ) 1 := by
  have h := strictMono_frontTime hc
  have he : frontTime c s ∈ Icc (frontTime c 0) (frontTime c 1) ↔ s ∈ Icc (0 : ℝ) 1 :=
    and_congr h.le_iff_le h.le_iff_le
  simpa [frontTime] using he

private theorem back_mem (hc : c ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    backTime c s ∈ Icc 0 c ↔ s ∈ Icc (0 : ℝ) 1 := by
  have h := strictMono_backTime hc
  have he : backTime c s ∈ Icc (backTime c 0) (backTime c 1) ↔ s ∈ Icc (0 : ℝ) 1 :=
    and_congr h.le_iff_le h.le_iff_le
  simpa [backTime] using he

private theorem append_cube (z : Times a) (y : Times b) :
    Fin.append z y ∈ cube (a + b) ↔ z ∈ cube a ∧ y ∈ cube b := by
  simp only [cube, mem_pi, mem_univ, forall_true_left, Fin.forall_fin_add,
    Fin.append_left, Fin.append_right]

/-- The appended tuple belongs to the closed piece exactly when both inputs lie in their domains. -/
theorem mem_part_append (hc : c ∈ Ioo (0 : ℝ) 1)
    (t : Times l) (u : Times r) (z : Times a) (y : Times b) :
    (Fin.append (frontTime c ∘ t) (backTime c ∘ u), Fin.append z y) ∈
      part (l + r) (a + b) l c ↔ (t, z) ∈ domain l a ∧ (u, y) ∈ domain r b := by
  have hf := strictMono_frontTime hc
  have hb := strictMono_backTime hc
  constructor
  · rintro ⟨⟨⟨hw, hs⟩, hzy⟩, hcut⟩
    obtain ⟨hz, hy⟩ := (append_cube z y).mp hzy
    refine ⟨⟨⟨?_, ?_⟩, hz⟩, ⟨⟨?_, ?_⟩, hy⟩⟩
    · intro i _
      apply (front_mem hc _).mp
      have h₀ := (hcut (i.castAdd r)).1 i.isLt
      have h₁ := (hw (i.castAdd r) (mem_univ _)).2
      simpa only [mem_Icc, Fin.append_left, Function.comp_apply] using And.intro h₀ h₁
    · intro i j hij
      apply hf.le_iff_le.mp
      simpa only [Fin.append_left, Function.comp_apply] using
        hs (show i.castAdd r ≤ j.castAdd r from hij)
    · intro j _
      apply (back_mem hc _).mp
      have h₀ := (hw (j.natAdd l) (mem_univ _)).1
      have h₁ := (hcut (j.natAdd l)).2 (Nat.le_add_right _ _)
      simpa only [mem_Icc, Fin.append_right, Function.comp_apply] using And.intro h₀ h₁
    · intro i j hij
      apply hb.le_iff_le.mp
      simpa only [Fin.append_right, Function.comp_apply] using
        hs ((Fin.natAdd_le_natAdd_iff l).mpr hij)
  · rintro ⟨⟨ht, hz⟩, ⟨hu, hy⟩⟩
    have hf' (i : Fin l) := (front_mem hc _).mpr (ht.1 i (mem_univ _))
    have hb' (j : Fin r) := (back_mem hc _).mpr (hu.1 j (mem_univ _))
    refine ⟨⟨⟨?_, ?_⟩, (append_cube z y).mpr ⟨hz, hy⟩⟩, ?_⟩
    · apply (append_cube _ _).mpr
      exact ⟨fun i _ => ⟨hc.1.le.trans (hf' i).1, (hf' i).2⟩,
        fun j _ => ⟨(hb' j).1, (hb' j).2.trans hc.2.le⟩⟩
    · intro i j hij
      cases i using Fin.addCases <;> cases j using Fin.addCases <;>
        simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
      · exact hf.monotone (ht.2 hij)
      · exact (hb' _).2.trans (hf' _).1
      · simp only [Fin.le_def, Fin.val_castAdd, Fin.val_natAdd] at hij
        omega
      · exact hb.monotone (hu.2 ((Fin.natAdd_le_natAdd_iff l).mp hij))
    · intro k
      cases k using Fin.addCases with
      | left i =>
        simp only [Fin.append_left]
        exact ⟨fun _ => (hf' i).1, fun h => (i.isLt.not_ge h).elim⟩
      | right j =>
        simp only [Fin.append_right]
        exact ⟨fun h => (Nat.not_lt_of_ge (Nat.le_add_right _ _) h).elim, fun _ => (hb' j).2⟩

end GlobalResolutions.Kernel.Upper
