module

public import GlobalResolutions.CEArityProjection
public import GlobalResolutions.CELinearPart

@[expose] public section

/-!
# Projection onto cogenerators

Every element of the split algebra is a finite sum of its arity components.
In arity one the projection takes values in the direct sum of the generators.
-/

open DirectSum

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable (A : Type*) [CommRing A] (G : ℕ → Type*)
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

/-- A finite arity bound for each element, including inhomogeneous sums. -/
theorem exists_sum_arityProjection (z : Split A G) :
    ∃ n : ℕ, ∀ m : ℕ, n ≤ m → (∑ k : Fin (m + 1), arityProjection A G k.val z) = z := by
  induction z using word_induction A G with
  | words w =>
    refine ⟨(inputWeight w).toNat, fun m hm => ?_⟩
    exact sum_arityProjection A G m (wordValue_homogeneous A w) (Int.toNat_le.mp hm)
  | smul a hx =>
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, fun m hm => ?_⟩
    simp only [map_smul, ← Finset.smul_sum, hn m hm]
  | add hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨max n m, fun k hk => ?_⟩
    obtain ⟨hnk, hmk⟩ := max_le_iff.mp hk
    simp only [map_add, Finset.sum_add_distrib, hn k hnk, hm k hmk]

theorem eq_iff_arityProjection (x y : Split A G) :
    x = y ↔ ∀ k, arityProjection A G k x = arityProjection A G k y := by
  constructor
  · rintro rfl k
    rfl
  · intro h
    obtain ⟨n, hn⟩ := exists_sum_arityProjection A G (x - y)
    rw [← sub_eq_zero, ← hn n le_rfl]
    simp only [map_sub, h, sub_self, Finset.sum_const_zero]

theorem arityProjection_one_linearPart (y : ⨁ i, G i) :
    arityProjection A G 1 (linearPart A G y) = linearPart A G y := by
  induction y using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of i x =>
    rw [linearPart_of]
    simpa only [wordValue_cons, wordValue_nil, mul_one] using
      (arityProjection_word A G 1 [⟨i, x⟩]).trans (ite_eq_left rfl)
  | add u v hu hv => rw [map_add, map_add, hu, hv]

theorem arityProjection_one_mem_range_linearPart (z : Split A G) :
    arityProjection A G 1 z ∈ LinearMap.range (linearPart A G) := by
  induction z using word_induction A G with
  | words w =>
    rw [arityProjection_word]
    split
    · obtain ⟨⟨i, x⟩, rfl⟩ := List.length_eq_one_iff.mp ‹w.length = 1›
      exact ⟨DirectSum.of G i x, by rw [linearPart_of, wordValue_cons, wordValue_nil, mul_one]⟩
    · exact (linearPart A G).range.zero_mem
  | smul a hx =>
    rw [map_smul]
    exact (linearPart A G).range.smul_mem a hx
  | add hx hy =>
    rw [map_add]
    exact (linearPart A G).range.add_mem hx hy

/-- Projection onto the direct sum of suspended generators. -/
def cogeneratorProjection : Split A G →ₗ[A] (⨁ i, G i) :=
  (LinearEquiv.ofInjective (linearPart A G) (linearPart_injective A G)).symm.toLinearMap.comp
    ((arityProjection A G 1).codRestrict _ (arityProjection_one_mem_range_linearPart A G))

theorem linearPart_cogeneratorProjection (z : Split A G) :
    linearPart A G (cogeneratorProjection A G z) = arityProjection A G 1 z :=
  LinearEquiv.ofInjective_symm_apply (linearPart A G) (h := linearPart_injective A G)
    ⟨_, arityProjection_one_mem_range_linearPart A G z⟩

theorem cogeneratorProjection_linearPart (y : ⨁ i, G i) :
    cogeneratorProjection A G (linearPart A G y) = y := by
  apply linearPart_injective A G
  rw [linearPart_cogeneratorProjection, arityProjection_one_linearPart]

theorem arityProjection_one_eq_iff_existsUnique_linearPart (z : Split A G) :
    arityProjection A G 1 z = z ↔ ∃! y : (⨁ i, G i), linearPart A G y = z := by
  constructor
  · intro hz
    have he := (linearPart_cogeneratorProjection A G z).trans hz
    exact ⟨_, he, fun y hy => linearPart_injective A G (hy.trans he.symm)⟩
  · rintro ⟨y, rfl, _⟩
    exact arityProjection_one_linearPart A G y

end GlobalResolutions.Kernel.CE
