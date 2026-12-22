module

public import Submersion.Interval.Fractions.Norm
public import Submersion.Interval.Fractions.Pivot

/-!
# Reducing the full rational theorem to a normalized polynomial block

The hypothesis on the block solution asks for the inclusion of one
pointwise image. The opposite inclusion follows from the product.
The output degree and the order of the input jet precede the input.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Fractions

open Local Polynomial

variable {a J K : ℝ} {b q r D E m s : ℕ}

def image (A : Mat b q) := Set.range fun v : Fin q → ℝ ↦ mix A v

/-- The quantitative assertion of the rational interval theorem. -/
def RationalFactors (a : ℝ) (b q r D m : ℕ) : Prop :=
  ∃ s E : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ M : ℝ → Mat b q, Entries a D M → GenericRank a r M →
    ∃ (C : ℝ → Mat b r) (L : ℝ → Mat r q), Entries a E C ∧ Entries a E L ∧
      (∀ t ∈ window a, M t = mix (C t) (L t) ∧ image (C t) = image (M t)) ∧
      fullNorm a m C + fullNorm a m L ≤ K * √(fullNorm a s M)

/-- At a real zero, both input blocks are available to produce the left image. -/
def Frame (a : ℝ) (m E : ℕ) (K : ℝ) (Z : ℝ → Mat b r) (W : ℝ → Mat b q) : Prop :=
  ∃ (C : ℝ → Mat b r) (L : ℝ → Mat r q), Entries a E C ∧ Entries a E L ∧
    Bound (window a) m C K ∧ Bound (window a) m L K ∧
    ∀ t ∈ window a, W t = mix (C t) (L t) ∧
      ∀ w : Fin r → ℝ, ∃ u : Fin r → ℝ, ∃ v : Fin q → ℝ,
        mix (C t) w = mix (Z t) u + mix (W t) v

def Block (a : ℝ) (b q r D m : ℕ) : Prop :=
  ∃ s E : ℕ, ∃ K : ℝ, 0 ≤ K ∧
    ∀ (h : ℝ[X]) (Y : Fin r → Fin q → ℝ[X]) (Z : ℝ → Mat b r) (W : ℝ → Mat b q),
    Small a D h → (∃ x ∈ window a, |h.eval x| = 1) →
    (∀ i j, Small a D (Y i j)) → Entries a D Z →
    Bound (window a) s Z 1 → Bound (window a) s W 1 →
    (∀ t ∈ window a, h.eval t • W t = mix (Z t) (evaluation Y t)) →
    Frame a m E K Z W

theorem factor_image {A : Mat b q} {C : Mat b r} {L : Mat r q}
    (eq : A = mix C L) (h : ∀ u : Fin r → ℝ, ∃ v : Fin q → ℝ, mix A v = mix C u) :
    image C = image A := by
  refine Set.Subset.antisymm (fun _ ⟨u, hu⟩ ↦ hu ▸ h u) ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨mix L v, by simp only [eq, mix_assoc]⟩

theorem normalize_cancel {M : ℝ → Mat b q} (bM : Bound (window a) s M J)
    {t : ℝ} (ht : t ∈ window a) : J • J⁻¹ • M t = M t := by
  by_cases h : J = 0
  · have z : M t = 0 := norm_le_zero_iff.mp (by simpa [h] using bM.jets.2 t ht 0 s.zero_le)
    simp [z]
  rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem restore {M : ℝ → Mat b q} (bM : Bound (window a) s M J)
    (v : Fin r → Fin q)
    (f : Frame a m E K (fun t ↦ J⁻¹ • columns (M t) v) (fun t ↦ J⁻¹ • M t)) :
    ∃ (C : ℝ → Mat b r) (L : ℝ → Mat r q), Entries a E C ∧ Entries a E L ∧
      (∀ t ∈ window a, M t = mix (C t) (L t) ∧ image (C t) = image (M t)) ∧
      fullNorm a m C + fullNorm a m L ≤
        ((√((b:ℝ)*r) + √((r:ℝ)*q))*K + 1) * √J := by
  obtain ⟨C, L, c, l, bc, bl, h⟩ := f
  refine ⟨_, _, c.scale (√J), l.scale (√J), ?_, ?_⟩
  · intro t ht
    have eq : M t = mix (√J • C t) (√J • L t) := by
      rw [smul_mix, mix_smul, smul_smul, Real.mul_self_sqrt bM.jets.1, ← (h t ht).1,
        normalize_cancel bM ht]
    refine ⟨eq, factor_image eq ?_⟩
    intro w
    obtain ⟨u, y, e⟩ := (h t ht).2 w
    obtain ⟨x, ex⟩ := columns_image (M t) v u
    refine ⟨√J • J⁻¹ • (x+y), ?_⟩
    rw [mix_smul, mix_smul, mix_add, ex, smul_mix, e, smul_mix, smul_mix, smul_add]
  apply (add_le_add (fullNorm_le (bound_scale bc (Real.sqrt_nonneg J)).frob)
    (fullNorm_le (bound_scale bl (Real.sqrt_nonneg J)).frob)).trans
  nlinarith only [Real.sqrt_nonneg J]

theorem reduction (ha : 0 < a)
    (step : Block a b q r (max D (pivotDegree b q r D)) m) :
    RationalFactors a b q r D m := by
  obtain ⟨s, E, K, p, solve⟩ := step
  refine ⟨s, E, (√((b:ℝ)*r) + √((r:ℝ)*q))*K + 1, by positivity, ?_⟩
  intro M h rk
  obtain ⟨v, P, Y, sp, hit, sy, id⟩ := pivot ha h rk
  have bM := fullNorm_bound ha h s
  let J := fullNorm a s M
  have bW : Bound (window a) s (fun t ↦ J⁻¹ • M t) 1 :=
    (bound_scale bM (inv_nonneg.mpr bM.jets.1)).weaken inv_mul_le_one
  have z : Entries a D (fun t ↦ columns (M t) v) := fun i j ↦ h i (v j)
  have le : pivotDegree b q r D ≤ max D (pivotDegree b q r D) := le_max_right _ _
  refine restore bM v (solve P Y _ _ ⟨sp.1.trans le, sp.2⟩ hit
    (fun i j ↦ ⟨(sy i j).1.trans le, (sy i j).2⟩)
    ((z.scale J⁻¹).weaken (le_max_left _ _)) (bound_columns bW v) bW ?_)
  intro t ht
  change P.eval t • J⁻¹ • M t = mix (J⁻¹ • columns (M t) v) (evaluation Y t)
  rw [smul_comm, id t ht, smul_mix]

end Submersion.Interval.Fractions
