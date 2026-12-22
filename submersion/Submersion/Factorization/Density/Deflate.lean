module

public import Submersion.Factorization.Density.Extract

/-!
# Removing all zeros on a compact set

A product of powers records all zeros. Each point only needs division by
the power at that point. The derivative loss is bounded by the largest
multiplicity, independently of the number of zeros.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Factorization.Density

theorem finite_zeros {K : Set ℝ} (c : IsCompact K) {v : Two}
    (s : Continuous (energy v))
    (localPair : ∀ z ∈ K, ∃ (l : ℕ) (w : Two), Continuous (energy w) ∧
      energy w z ≠ 0 ∧ ∀ i t, v i t = (t-z)^l * w i t) :
    (K ∩ {t | energy v t = 0}).Finite := by
  apply (c.inter_right (isClosed_eq s continuous_const)).finite
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  rintro z ⟨hz, zero⟩
  obtain ⟨l, w, cw, p, e⟩ := localPair z hz
  refine ⟨{t | energy w t ≠ 0}, isOpen_ne_fun cw continuous_const, ?_⟩
  apply Set.Subset.antisymm
  · rintro t ⟨off, _, ht⟩
    change t = z
    by_contra ne
    have nn := pow_ne_zero l (sub_ne_zero.mpr ne)
    have eq := energy_scale (w := w) (c := (t-z)^l) (fun i ↦ e i t)
    exact (mul_ne_zero (pow_ne_zero _ nn) off) (eq.symm.trans ht)
  · exact singleton_subset_iff.mpr ⟨p, hz, zero⟩

private def poly (l : ℝ → ℕ) (S : Finset ℝ) (t : ℝ) := ∏ z ∈ S, (t-z)^(l z)

private theorem poly_smooth (l : ℝ → ℕ) (S : Finset ℝ) :
    ContDiff ℝ ∞ (poly l S) := by
  unfold poly
  exact contDiff_prod fun z _ ↦ (contDiff_id.sub contDiff_const).pow (l z)

private theorem poly_ne (l : ℝ → ℕ) {S : Finset ℝ} {t : ℝ} (ht : t ∉ S) :
    poly l S t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hz ↦
    pow_ne_zero _ (sub_ne_zero.mpr fun eq ↦ ht (eq.symm ▸ hz))

theorem deflate {M m : ℕ} {K : Set ℝ} (compact : IsCompact K)
    {v : Two} (s : ∀ i, ContDiff ℝ (↑(m+M)) (v i)) (sm : ContDiff ℝ ∞ (energy v))
    (off : ∀ z ∈ K, ¬ Deep (energy v) M z) :
    ∃ (d : ℝ → ℝ) (p : Two), ContDiff ℝ ∞ d ∧ (∀ i, ContDiff ℝ m (p i)) ∧
      ContDiff ℝ ∞ (energy p) ∧ (∀ t ∈ K, energy p t ≠ 0) ∧
      ∀ i t, v i t = d t * p i t := by
  classical
  choose! l w _ sw ew pos val using fun z hz ↦ extract M m s sm (off z hz)
  have finite := finite_zeros compact sm.continuous (fun z hz ↦
    ⟨l z, w z, (ew z hz).continuous, pos z hz, val z hz⟩)
  let S := finite.toFinset
  have mem (z : ℝ) : z ∈ S ↔ z ∈ K ∧ energy v z = 0 := finite.mem_toFinset
  let p (i : Fin 2) (x : ℝ) :=
    if x ∈ S then w x i x / poly l (S.erase x) x else v i x / poly l S x
  have peel (z) (h : z ∈ S) (t) :
      poly l S t = (t-z)^(l z) * poly l (S.erase z) t :=
    (Finset.mul_prod_erase S (fun a ↦ (t-a)^(l a)) h).symm
  have near (x : ℝ) : ∃ (u : Two) (D : ℝ → ℝ),
      (∀ i, ContDiff ℝ m (u i)) ∧ ContDiff ℝ ∞ (energy u) ∧
      ContDiff ℝ ∞ D ∧ D x ≠ 0 ∧ (x ∈ K → energy u x ≠ 0) ∧
      ∀ i, p i =ᶠ[𝓝 x] fun t ↦ u i t / D t := by
    by_cases hx : x ∈ S
    · have hk := ((mem x).mp hx).1
      refine ⟨w x, poly l (S.erase x), sw x hk, ew x hk, poly_smooth _ _,
        poly_ne _ (Finset.notMem_erase _ _), fun _ ↦ pos x hk, ?_⟩
      intro i
      have openSet := (S.erase x).finite_toSet.isClosed.isOpen_compl
      filter_upwards [openSet.eventually_mem (show x ∉ S.erase x from Finset.notMem_erase _ _)]
        with t ht
      by_cases eq : t = x
      · subst t
        simp [p, hx]
      · have out : t ∉ S := fun h ↦ ht (Finset.mem_erase.mpr ⟨eq,h⟩)
        rw [show p i t = _ from ite_eq_right out, val x hk i, peel x hx,
          mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr eq))]
    · refine ⟨v, poly l S, fun i ↦ (s i).of_le (by exact_mod_cast Nat.le_add_right m M),
        sm, poly_smooth _ _, poly_ne _ hx, fun h eq ↦ hx ((mem _).mpr ⟨h,eq⟩), ?_⟩
      intro i
      filter_upwards [S.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht
      exact ite_eq_right ht
  have regular (x : ℝ) : (∀ i, ContDiffAt ℝ m (p i) x) ∧
      ContDiffAt ℝ ∞ (energy p) x ∧ (x ∈ K → energy p x ≠ 0) := by
    obtain ⟨u,D,a,b,c,ne,pu,e⟩ := near x
    have eq : energy p =ᶠ[𝓝 x] (fun t ↦ energy u t / D t ^ 2) := by
      filter_upwards [eventually_all.mpr e] with t ht
      simp only [energy, ht, div_pow, Finset.sum_div]
    refine ⟨fun i ↦ ((a i).contDiffAt.div (c.contDiffAt.of_le (by simp)) ne
      ).congr_of_eventuallyEq (e i), ?_, ?_⟩
    · exact (b.contDiffAt.div (c.contDiffAt.pow 2) (pow_ne_zero _ ne)).congr_of_eventuallyEq eq
    · intro hx
      rw [eq.eq_of_nhds]
      exact div_ne_zero (pu hx) (pow_ne_zero _ ne)
  refine ⟨poly l S, p, poly_smooth _ _, fun i ↦ contDiff_iff_contDiffAt.mpr
    (fun x ↦ (regular x).1 i), contDiff_iff_contDiffAt.mpr (fun x ↦ (regular x).2.1),
    fun x ↦ (regular x).2.2, ?_⟩
  intro i t
  unfold p
  split
  · next ht =>
    rw [val t ((mem t).mp ht).1 i, peel t ht, mul_assoc,
      mul_div_cancel₀ _ (poly_ne l (Finset.notMem_erase _ _))]
  · next ht => rw [mul_div_cancel₀ _ (poly_ne l ht)]

end Submersion.Factorization.Density
