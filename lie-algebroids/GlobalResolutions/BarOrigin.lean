module

public import GlobalResolutions.BarLabels

@[expose] public section

/-!
# Preserving the labels beside a changed slot

The changed letter counts as one distinguished input. The old subword
contained c morphisms. Unchanged labels to the left must therefore shift
by c − 1 when read in the original word.
-/

open GlobalResolutions.Kernel.Twist

noncomputable section

namespace GlobalResolutions.Kernel.Bar

variable {n k c : ℕ}

def oldObject (e : n + c = k) (a : Fin (n + 1)) (i : Fin (n + 2)) : Fin (k + 1) :=
  ⟨if i.val ≤ a.val then i.val else i.val - 1 + c, by split <;> omega⟩

def oldMorphism (e : n + c = k) (a i : Fin (n + 1)) (h : i ≠ a) : Fin k :=
  ⟨if i.val < a.val then i.val else i.val - 1 + c, by split <;> omega⟩

/-- The single new slot has no original label. All other labels are retained. -/
def origin (e : n + c = k) (a : Fin (n + 1)) : Input (n + 1) → Option (Input k)
  | .inl i => some (.inl (oldObject e a i))
  | .inr i => if h : i = a then none else some (.inr (oldMorphism e a i h))

private def recover (c a : ℕ) : Address → Option Address
  | (false, i) => some (false, if i ≤ a then i else i - 1 + c)
  | (true, i) => if i = a then none else some (true, if i < a then i else i - 1 + c)

private theorem address_origin (e : n + c = k) (a : Fin (n + 1)) :
    Option.map address ∘ origin e a = recover c a.val ∘ address := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    by_cases hi : i = a
    · simp [hi, origin, address, recover]
    · simp [origin, oldMorphism, address, recover, hi, (show i.val ≠ a.val from fun he => hi (Fin.ext he))]

private theorem recover_back (l : List Bool) (c a : ℕ) (h : l.count true ≤ a) :
    (addresses 0 l).map (recover c a) = (addresses 0 l).map some := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ht : l.count true ≤ a := le_trans (by simp [List.count_cons]) h
    cases b with
    | false => simp [addresses, ih ht, recover, ht]
    | true =>
      rw [List.count_cons_self] at h
      have hs : l.count true < a := h
      simp [addresses, ih ht, recover, hs, hs.ne]

private theorem recover_front (l : List Bool) (c a : ℕ) :
    (addresses (a + 1) l).map (recover c a) = (addresses (c + a) l).map some := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have ht : a < l.count true + (a + 1) := by omega
    have he : l.count true + (a + 1) - 1 + c = l.count true + (c + a) := by omega
    cases b <;> simp only [addresses, List.map_cons, ih, recover, ite_eq_right ht.not_ge,
      ite_eq_right ht.ne', ite_eq_right ht.not_gt, he]

variable {marker : List Bool} (u : Occurrence k marker) (e : n + marker.count true = k)

/-- The label list after the replacement is exactly the original prefix,
one new letter, and the original suffix. The statement is about the input
names used by the integrals, independently of the values of the forms. -/
theorem Occurrence.replacement_labels :
    (labels (u.sides e).marked).map (origin e (u.sides e).focus) =
      ((labels u.counts).take u.start).map some ++
        none :: ((labels u.counts).drop (u.start + marker.length)).map some := by
  apply List.map_injective_iff.mpr (Option.map_injective address_injective)
  rw [List.map_map, address_origin, ← List.map_map, address_labels, Sides.blocks_marked,
    addresses_append, List.count_cons_self]
  simp only [Nat.add_zero, List.map_append, addresses, List.map_cons]
  have hs : @Option.map (Input k) Address address ∘ some = some ∘ address := rfl
  rw [List.map_map, List.map_map, hs, ← List.map_map, ← List.map_map,
    u.front_labels, u.back_labels]
  simp only [Sides.focus, Occurrence.sides, recover_front, recover_back _ _ _ le_rfl,
    recover, ite_true, Option.map_none]

end GlobalResolutions.Kernel.Bar
