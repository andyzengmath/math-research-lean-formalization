module

public import BanachK.ApproxColimit
public import BanachK.WienerRing

/-!
# Wiener rings over an approximate colimit

If the normed rings `A i` approximate `B`, then the Wiener rings `Wiener (A i)` approximate
`Wiener B` (`ApproxColimit.wiener`). For a fixed additive submonoid of `ℤ`, the subrings of series
with exponents in it approximate the corresponding subring of `Wiener B`
(`ApproxColimit.supported`).

A series over `B` is close to a Laurent polynomial, which has finitely many coefficients, and these
are close to coefficients from one stage. A strict bound on the norm of the image of a series is
detected at a later stage as follows. The series is close to a Laurent polynomial, a strict bound
for its image concerns finitely many coefficients, and the maps do not increase the norm of the
difference.
-/

@[expose] public section

namespace BanachK

open CategoryTheory LaurentPolynomial
open scoped NNReal

universe v w u

variable {J : Type w} [Category.{v} J] {A : J → Type u} [∀ i, NormedRing (A i)]
  {B : Type*} [NormedRing B] {f : ∀ ⦃i j : J⦄, (i ⟶ j) → A i →+* A j} {g : ∀ i, A i →+* B}

namespace ApproxColimit

variable [IsFiltered J]

/-- A Laurent polynomial over `B` is close to the image of one over some stage. -/
theorem exists_laurent_near (h : ApproxColimit A f g) (p : B[T;T⁻¹]) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : J) (q : (A i)[T;T⁻¹]), ‖laurentMap (g i) q - p‖ < ε := by
  have hc : Continuous fun y : p.coeff.support → B ↦ ∑ n, (.single n.val (y n) : B[T;T⁻¹]) :=
    continuous_finsetSum _ fun n _ ↦ (continuous_laurent_single n.val).comp (continuous_apply n)
  have hp : ∑ n : p.coeff.support, .single n.val (p.coeff n) = p :=
    (Finset.sum_coe_sort _ fun n ↦ AddMonoidAlgebra.single n (p.coeff n)).trans
      (AddMonoidAlgebra.sum_coeff_single p)
  obtain ⟨i, -, x, hx⟩ := h.exists_mem_of_isOpen IsFiltered.nonempty.some
    (U := {y : p.coeff.support → B | ‖∑ n, (.single n.val (y n) : B[T;T⁻¹]) - p‖ < ε})
    (isOpen_lt (hc.sub continuous_const).norm continuous_const)
    ⟨fun n ↦ p.coeff n, by rwa [Set.mem_ofPred_eq, hp, sub_self, norm_zero]⟩
  refine ⟨i, ∑ n, .single n.val (x n), ?_⟩
  simp only [laurentMap, map_sum, AddMonoidAlgebra.mapRingHom_single]
  exact hx

/-- A strict bound on the norm of the image of a Laurent polynomial holds at a later stage. -/
theorem exists_norm_laurent_lt (h : ApproxColimit A f g) {i : J} (q : (A i)[T;T⁻¹]) {ε : ℝ}
    (hq : ‖laurentMap (g i) q‖ < ε) : ∃ (j : J) (φ : i ⟶ j), ‖laurentMap (f φ) q‖ < ε := by
  simp only [norm_laurentMap_eq_sum, ← Finset.sum_coe_sort q.coeff.support] at hq ⊢
  simpa only [NNReal.coe_sum, coe_nnNorm] using
    h.exists_apply_nnNorm_lt (fun n : q.coeff.support ↦ q.coeff n) (Φ := fun t ↦ ∑ n, t n)
      (by fun_prop) (fun s t hst ↦ Finset.sum_le_sum fun n _ ↦ hst n)
      (by simpa only [NNReal.coe_sum, coe_nnNorm] using hq)

/-- Wiener rings over an approximate colimit form an approximate colimit. -/
theorem wiener (h : ApproxColimit A f g) :
    ApproxColimit (fun i ↦ Wiener (A i)) (fun _ _ φ ↦ Wiener.map (f φ) (h.norm_map_le φ))
      (fun i ↦ Wiener.map (g i) (h.norm_to_le i)) where
  map_map _ _ _ φ ψ x := Wiener.map_map _ _ _ _ _ _ (h.map_map φ ψ) x
  to_map _ _ φ x := Wiener.map_map _ _ _ _ _ _ (h.to_map φ) x
  norm_map_le _ _ _ x := Wiener.norm_map_le _ _ x
  norm_to_le _ x := Wiener.norm_map_le _ _ x
  exists_near b ε hε := by
    obtain ⟨p, hp⟩ := Metric.denseRange_iff.1 Wiener.denseRange_toWiener b (ε / 2) (half_pos hε)
    obtain ⟨i, q, hq⟩ := h.exists_laurent_near p (half_pos hε)
    refine ⟨i, toWiener (A i) q, ?_⟩
    rw [dist_eq_norm, norm_sub_rev] at hp
    have e : Wiener.map (g i) (h.norm_to_le i) (toWiener (A i) q) - b =
        toWiener B (laurentMap (g i) q - p) + (toWiener B p - b) := by
      rw [Wiener.map_toWiener, map_sub]; abel
    rw [e]
    calc _ ≤ ‖toWiener B (laurentMap (g i) q - p)‖ + ‖toWiener B p - b‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := by rw [Wiener.norm_toWiener]; exact add_lt_add hq hp
      _ = ε := add_halves ε
  exists_norm_lt {i} x ε hx := by
    set r := ‖Wiener.map (g i) (h.norm_to_le i) x‖
    have hδ : 0 < (ε - r) / 3 := by linarith
    obtain ⟨q, hq⟩ := Metric.denseRange_iff.1 Wiener.denseRange_toWiener x _ hδ
    rw [dist_eq_norm] at hq
    have hq' : ‖laurentMap (g i) q‖ < r + (ε - r) / 3 := by
      have e : toWiener B (laurentMap (g i) q) = Wiener.map (g i) (h.norm_to_le i) x -
          Wiener.map (g i) (h.norm_to_le i) (x - toWiener (A i) q) := by
        rw [← map_sub, sub_sub_cancel, Wiener.map_toWiener]
      rw [← Wiener.norm_toWiener, e]
      calc _ ≤ r + ‖Wiener.map (g i) (h.norm_to_le i) (x - toWiener (A i) q)‖ := norm_sub_le _ _
        _ < r + (ε - r) / 3 := by gcongr; exact (Wiener.norm_map_le _ _ _).trans_lt hq
    obtain ⟨j, φ, hφ⟩ := h.exists_norm_laurent_lt q hq'
    refine ⟨j, φ, ?_⟩
    have e : Wiener.map (f φ) (h.norm_map_le φ) x = toWiener (A j) (laurentMap (f φ) q) +
        Wiener.map (f φ) (h.norm_map_le φ) (x - toWiener (A i) q) := by
      rw [← Wiener.map_toWiener (f φ) (h.norm_map_le φ), ← map_add, add_sub_cancel]
    rw [e]
    calc _ ≤ ‖toWiener (A j) (laurentMap (f φ) q)‖ +
          ‖Wiener.map (f φ) (h.norm_map_le φ) (x - toWiener (A i) q)‖ := norm_add_le _ _
      _ < (r + (ε - r) / 3) + (ε - r) / 3 := by
          rw [Wiener.norm_toWiener]
          exact add_lt_add hφ ((Wiener.norm_map_le _ _ _).trans_lt hq)
      _ < ε := by linarith

/-- Rings of series with exponents in `S` over an approximate colimit form an approximate
colimit. -/
theorem supported (h : ApproxColimit A f g) (S : AddSubmonoid ℤ) :
    ApproxColimit (fun i ↦ Wiener.supported (E := A i) S)
      (fun _ _ φ ↦ Wiener.mapSupported (f φ) (h.norm_map_le φ) S)
      (fun i ↦ Wiener.mapSupported (g i) (h.norm_to_le i) S) where
  map_map i _ _ φ ψ x := Subtype.ext (h.wiener.map_map φ ψ (x : Wiener (A i)))
  to_map i _ φ x := Subtype.ext (h.wiener.to_map φ (x : Wiener (A i)))
  norm_map_le i _ φ x := h.wiener.norm_map_le φ (x : Wiener (A i))
  norm_to_le i x := h.wiener.norm_to_le i (x : Wiener (A i))
  exists_near b ε hε := by
    obtain ⟨i, x, hx⟩ := h.wiener.exists_near (b : Wiener B) hε
    refine ⟨i, ⟨Wiener.trunc S x, Wiener.trunc_mem_supported S subset_rfl x⟩, ?_⟩
    change ‖Wiener.map (g i) (h.norm_to_le i) (Wiener.trunc S x) - (b : Wiener B)‖ < ε
    have e : Wiener.map (g i) (h.norm_to_le i) (Wiener.trunc S x) - (b : Wiener B) =
        Wiener.trunc S (Wiener.map (g i) (h.norm_to_le i) x - (b : Wiener B)) := by
      rw [map_sub, Wiener.map_trunc, Wiener.mem_supported.1 b.property]
    rw [e]
    exact (Wiener.norm_trunc_le _ _).trans_lt hx
  exists_norm_lt {i} x ε hx := h.wiener.exists_norm_lt (x : Wiener (A i)) hx

end ApproxColimit

end BanachK
