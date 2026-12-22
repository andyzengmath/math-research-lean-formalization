module

public import Submersion.Interval.Windows.Atlas

/-!
# Joining pairs of different widths

The same operation joins two ordinary charts and then appends the
additional columns used at the isolated high-order zeros.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly Local

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {d n m j M : ℕ} {X : Rows H d} {Z : Pair H d n} {W : Pair H d m}
  {K R x : ℝ}

def cat (T : Pair H d n × Pair H d m) : Pair H d (n+m) :=
  (fun i ↦ Fin.append (T.1.1 i) (T.2.1 i), Fin.append T.1.2 T.2.2)

theorem cat_norm (T : Pair H d n × Pair H d m) : ‖cat T‖ ≤ ‖T‖ := by
  have parts {k : ℕ} (Y : Pair H d k) (le : ‖Y‖ ≤ ‖T‖) :
      (∀ i j, ‖Y.1 i j‖ ≤ ‖T‖) ∧ ∀ j, ‖Y.2 j‖ ≤ ‖T‖ := by
    rw [Prod.norm_def, max_le_iff] at le
    exact ⟨fun i j ↦ (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans le.1),
      fun j ↦ (norm_le_pi_norm _ _).trans le.2⟩
  have l := parts T.1 (by rw [Prod.norm_def T]; exact le_max_left _ _)
  have r := parts T.2 (by rw [Prod.norm_def T]; exact le_max_right _ _)
  rw [Prod.norm_def (cat T), max_le_iff]
  refine ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_,
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _), Fin.forall_fin_add]
    simp only [cat, Fin.append_left, Fin.append_right]
    exact ⟨l.1 i, r.1 i⟩
  · rw [Fin.forall_fin_add]
    simp only [cat, Fin.append_left, Fin.append_right]
    exact ⟨l.2, r.2⟩

def catL : (Pair H d n × Pair H d m) →L[ℝ] Pair H d (n+m) :=
  let L : (Pair H d n × Pair H d m) →ₗ[ℝ] Pair H d (n+m) :=
    { toFun := cat
      map_add' := by
        intro U V
        apply Prod.ext
        · funext i j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [cat, -Fin.natAdd_eq_addNat]
        · funext j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [cat, -Fin.natAdd_eq_addNat]
      map_smul' := by
        intro a U
        apply Prod.ext
        · funext i j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [cat, -Fin.natAdd_eq_addNat]
        · funext j
          refine Fin.addCases ?_ ?_ j <;> intro k <;> simp [cat, -Fin.natAdd_eq_addNat] }
  L.mkContinuous 1 fun T ↦ by rw [one_mul]; exact cat_norm T

theorem cat_product (Z : Pair H d n) (W : Pair H d m) (v : H) (i : Fin d) :
    applyPair (cat (Z,W)) v i = applyPair Z v i + applyPair W v i := by
  unfold applyPair
  rw [Fin.sum_univ_add]
  simp only [cat, Fin.append_left, Fin.append_right]

theorem cat_image (z : ∀ j, ∃ v, ∀ i, Z.1 i j = X i v)
    (w : ∀ j, ∃ v, ∀ i, W.1 i j = X i v) :
    ∀ j, ∃ v, ∀ i, (cat (Z,W)).1 i j = X i v := by
  rw [Fin.forall_fin_add]
  simpa only [cat, Fin.append_left, Fin.append_right] using And.intro z w

theorem cat_weighted (z : Represents X Z) (w : Represents X W) {a b : ℝ}
    (eq : a^2 + b^2 = 1) : Represents X (cat (a • Z, b • W)) := by
  constructor
  · intro v i
    rw [cat_product, apply_scaled, apply_scaled, ← z.product, ← w.product, ← add_mul, eq, one_mul]
  · have left {k : ℕ} {T : Pair H d k} (h : Represents X T) (c : ℝ) :
        ∀ j, ∃ v, ∀ i, (c • T).1 i j = X i v := by
      intro j
      obtain ⟨v, hv⟩ := h.image j
      exact ⟨c • v, fun i ↦ by rw [Prod.smul_fst, Pi.smul_apply, Pi.smul_apply, hv, map_smul]⟩
    exact cat_image (left z a) (left w b)

theorem cat_first (h : Represents X Z) :
    Represents X (cat (Z, (0 : Pair H d m))) := by
  refine ⟨?_, cat_image h.image (fun _ ↦ ⟨0, by simp⟩)⟩
  intro v i
  rw [cat_product, ← h.product]
  simp [applyPair]

theorem cat_second (h : Represents X W) :
    Represents X (cat ((0 : Pair H d n), W)) := by
  refine ⟨?_, cat_image (fun _ ↦ ⟨0, by simp⟩) h.image⟩
  intro v i
  rw [cat_product, ← h.product]
  simp [applyPair]

variable {F : ℝ → Pair H d n} {G : ℝ → Pair H d m}

theorem cat_smooth (sf : ContDiffAt ℝ ∞ F x) (sg : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (fun t ↦ cat (F t, G t)) x :=
  catL.contDiff.contDiffAt.comp x (sf.prodMk sg)

theorem cat_control (sf : ContDiffAt ℝ ∞ F x) (sg : ContDiffAt ℝ ∞ G x)
    (u : Control j M K R F x) (v : Control j M K R G x) :
    Control j M K R (fun t ↦ cat (F t, G t)) x := by
  intro i hi
  change ‖iteratedDeriv i (catL ∘ fun t ↦ (F t, G t)) x‖ ≤ _
  rw [linear_jet _ (sf.prodMk sg), pair_at sf sg]
  exact (cat_norm _).trans (by rw [Prod.norm_def]; exact max_le (u i hi) (v i hi))

theorem control_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : 0 ≤ K) (r : 0 ≤ R) : Control j M K R (fun _ ↦ (0 : V)) x := by
  intro i _
  simp
  positivity

theorem Control.congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ℝ → V} (h : Control j M K R f x) (e : g =ᶠ[𝓝 x] f) : Control j M K R g x := by
  intro i hi
  rw [e.iteratedDeriv_eq]
  exact h i hi

end Submersion.Interval.Windows
