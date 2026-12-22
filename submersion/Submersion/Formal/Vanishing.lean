module

public import Submersion.Formal.Slices
public import Submersion.Division.Local

/-!
# From the vanishing Taylor series to all mixed derivatives

A zero series kills every base direction. If all coefficient
functions vanish on the same open set, then differentiation in
a parameter direction also preserves this condition.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open MvPowerSeries Division

variable {d : ℕ} {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {b : Fin d → E} {p : E} {f : Smooth E}

theorem taylor_zero_iff :
    taylor b p f = 0 ↔ ∀ m, (jet (word b m) f).val p = 0 := by
  rw [MvPowerSeries.ext_iff]
  change (∀ m, (jet (word b m) f).val p / factorial m = coeff m 0) ↔ _
  simp only [coeff_zero, div_eq_zero_iff, (factorial_pos _).ne', or_false]

theorem taylor_zero (h : ∀ n, iteratedFDeriv ℝ n f.val p = 0) : taylor b p f = 0 := by
  apply taylor_zero_iff.mpr
  intro m
  obtain ⟨v, e⟩ := directions (word b m)
  rw [e, h]
  rfl

theorem value_zero (h : taylor b p f = 0) : f.val p = 0 := by
  rw [← expand_constant b, show expand b p f = 0 from h, map_zero]

theorem horizontal_zero (h : taylor b p f = 0) (m : Index d) (i : Fin d) :
    fderiv ℝ (jet (word b m) f).val p (b i) = 0 := by
  have e := taylor_zero_iff.mp h (m + Finsupp.single i 1)
  rw [jet_perm (word_next b m i), jet, jet_D] at e
  exact e

theorem linear_zero (L : Coord d →L[ℝ] ℝ) (h : ∀ i, L (axis i) = 0) (v : Coord d) :
    L v = 0 := by
  rw [← (Pi.basisFun ℝ (Fin d)).sum_repr v, map_sum]
  unfold axis at h
  exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, h, smul_zero]

theorem vanish_all (Q : Smooth E → Prop) (val : ∀ f, Q f → f.val p = 0)
    (step : ∀ f, Q f → ∀ v, Q (D v f)) (a : Q f) :
    ∀ n, iteratedFDeriv ℝ n f.val p = 0 := by
  intro n
  induction n generalizing f with
  | zero =>
    rw [← norm_eq_zero, norm_iteratedFDeriv_zero, val _ a, norm_zero]
  | succ n ih =>
    apply ContinuousMultilinearMap.ext
    intro v
    have eq := derivative_last n f p (Fin.init v) (v (Fin.last n))
    rw [Fin.snoc_init_self, ih (step _ a _)] at eq
    exact eq.symm

theorem base_zero_iff {f : Smooth (Coord d)} :
    base d f = 0 ↔ FlatAlong {0} f.val := by
  constructor
  · intro h x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    refine vanish_all (fun g ↦ base d g = 0) (fun g e ↦ value_zero e) ?_ h
    intro g e v
    apply taylor_zero_iff.mpr
    intro m
    rw [jet_D]
    exact linear_zero _ (horizontal_zero e m) v
  · exact fun h ↦ taylor_zero (h 0 (mem_singleton _))

variable {V : Set P} {F : Smooth (Coord d × P)}

theorem joint_D (op : IsOpen V) (h : ∀ y ∈ V, joint d P F y = 0) (v : Coord d × P) :
    ∀ y ∈ V, joint d P (D v F) y = 0 := by
  intro y hy
  apply taylor_zero_iff.mpr
  intro m
  rw [jet_D]
  let G := jet (word (horizontal P) m) F
  let L := fderiv ℝ G.val (0,y)
  have vertical : L (0,v.2) = 0 := by
    have eq : (G.val ∘ fun t ↦ (0,t)) =ᶠ[𝓝 y] fun _ ↦ 0 :=
      (op.eventually_mem hy).mono fun t ht ↦ taylor_zero_iff.mp (h t ht) m
    have e := eq.fderiv_eq (𝕜 := ℝ)
    rw [(((smooth G).differentiable (by simp) (0,y)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right 0 y)).fderiv, fderiv_const_apply] at e
    exact DFunLike.congr_fun e v.2
  have along : L (v.1,0) = 0 :=
    linear_zero (L.comp (ContinuousLinearMap.inl ℝ _ _)) (horizontal_zero (h y hy) m) v.1
  change L v = 0
  calc
    _ = L ((v.1,0) + (0,v.2)) := by simp
    _ = 0 := by rw [map_add, along, vertical, add_zero]

theorem joint_zero_iff (op : IsOpen V) :
    (∀ y ∈ V, joint d P F y = 0) ↔
      FlatAlong ((univ ×ˢ V) ∩ Division.over P {0}) F.val := by
  constructor
  · rintro h ⟨x,y⟩ ⟨⟨_,hy⟩,hx⟩
    change x = 0 at hx
    subst x
    exact vanish_all (fun G ↦ ∀ z ∈ V, joint d P G z = 0)
      (fun _ e ↦ value_zero (e y hy)) (fun _ ↦ joint_D op) h
  · intro h y hy
    exact taylor_zero (h (0,y) ⟨⟨mem_univ _, hy⟩, mem_singleton _⟩)

end Submersion.Formal
