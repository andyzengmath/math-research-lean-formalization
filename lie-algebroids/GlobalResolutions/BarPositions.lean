module

public import GlobalResolutions.BarReplacement

@[expose] public section

/-!
# All positions of a differential or merger

An operation using b + 1 consecutive letters has exactly N − b possible
positions in a word of length N. Take b = 0 for a differential and b = 1
for a merger. The original positions determine their own types.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {k b : ℕ}

/-- An insertion tuple and an actual starting position in the original word. -/
abbrev Position (k b : ℕ) := Σ j : Counts k, Fin ((blocks j).length - b)

/-- Consecutive slots to be changed, with their structure or morphism flags. -/
abbrev Pattern (k b : ℕ) :=
  {u : Fin (b + 1) → Bool // (List.ofFn u).count true ≤ k}

namespace Pattern

variable (t : Pattern k b)

def flags := List.ofFn t.val

theorem length_flags : t.flags.length = b + 1 := List.length_ofFn

/-- The number of morphisms outside the changing slots. -/
def remaining := k - t.flags.count true

theorem total : t.remaining + t.flags.count true = k := Nat.sub_add_cancel t.property

def mark : Occurrence k t.flags ≃ Fin (t.remaining + 1) × Counts (t.remaining + 1) :=
  replacementEquiv k t.flags t.total

def position (u : Occurrence k t.flags) : Position k b :=
  ⟨u.counts, u.start, by
    have h := u.fits
    rw [t.length_flags] at h
    omega⟩

end Pattern

/-- The flagged subword determines its pattern uniquely. -/
theorem positions_injective (k b : ℕ) : Function.Injective
    (fun z : Σ t : Pattern k b, Occurrence k t.flags => z.1.position z.2) := by
  rintro ⟨t,u⟩ ⟨s,v⟩ h
  change t.position u = s.position v at h
  have hc : u.counts = v.counts := congrArg Sigma.fst h
  have hi : u.start = v.start := congrArg (fun z => z.2.val) h
  have hf : t.flags = s.flags := by
    have h₁ := u.segment
    have h₂ := v.segment
    rw [t.length_flags, hc, hi] at h₁
    rw [s.length_flags] at h₂
    exact h₁.symm.trans h₂
  have hts : t = s := Subtype.ext (List.ofFn_injective hf)
  subst s
  rw [Occurrence.ext hc hi]

private theorem flags_of_length (l : List Bool) (h : l.length = b) :
    ∃ a : Fin b → Bool, List.ofFn a = l := by
  subst b
  exact ⟨l.get, List.ofFn_get _⟩

theorem positions_surjective (k b : ℕ) : Function.Surjective
    (fun z : Σ t : Pattern k b, Occurrence k t.flags => z.1.position z.2) := by
  rintro ⟨j,i⟩
  let l := ((blocks j).drop i.val).take (b+1)
  have hl : l.length = b+1 := by
    unfold l
    rw [List.length_take, List.length_drop, min_eq_left (by omega)]
  obtain ⟨u, hu⟩ := flags_of_length l hl
  have hc : (List.ofFn u).count true ≤ k := by
    rw [hu]
    apply le_trans _ (count_blocks j).le
    exact ((List.take_sublist _ _).trans (List.drop_sublist _ _)).count_le true
  let t : Pattern k b := ⟨u, hc⟩
  have fit : i.val + t.flags.length ≤ (blocks j).length := by
    rw [t.length_flags]
    omega
  have seg : ((blocks j).drop i.val).take t.flags.length = t.flags := by
    rw [t.length_flags]
    exact hu.symm
  exact ⟨⟨t, j, i.val, fit, seg⟩, rfl⟩

/-- Disjoint indexing by the actual types at the chosen position. -/
def positionEquiv (k b : ℕ) :
    (Σ t : Pattern k b, Occurrence k t.flags) ≃ Position k b :=
  Equiv.ofBijective _ ⟨positions_injective k b, positions_surjective k b⟩

end GlobalResolutions.Kernel.Bar
