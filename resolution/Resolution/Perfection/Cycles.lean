module

public import Resolution.Analysis.Correction
public import Resolution.Analysis.Local
public import Submersion.Division.Parameterized
public import Mathlib.RingTheory.Nakayama

/-!
# Cycles at the zero section

Let `N` and `M` be homogeneous matrices with smooth coefficients that form an exact sequence over
polynomials. At a point of the zero section the sequence is exact over smooth germs as soon as the
module of cycles is finitely generated. Indeed a cycle is a boundary up to a flat cycle, and a flat
cycle is the product of a function vanishing at the point with another cycle; so the assertion
follows from Nakayama's lemma.
-/

@[expose] public section

noncomputable section

open Filter Topology TopologicalSpace
open scoped ContDiff Matrix

namespace Resolution

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {V : Opens E}
  {c a b e : ℕ} {w₀ : Fin a → ℤ} {w₁ : Fin b → ℤ} {w₂ : Fin e → ℤ}

/-- A cycle that is flat along the zero section is the product of a smooth function of the normal
variable that vanishes at the origin and of another smooth cycle. -/
private theorem cycles_flat_division {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {z : E × Coord c → Fin b → ℝ} (hz : ContDiff ℝ ∞ z)
    (flat : Submersion.Division.FlatAlong {x | x.2 = 0} z)
    (cycle : ∀ x, x.1 ∈ V → valueMatrix M x *ᵥ z x = 0) :
    ∃ (r : Coord c → ℝ) (g : E × Coord c → Fin b → ℝ), ContDiff ℝ ∞ r ∧ r 0 = 0 ∧
      ContDiff ℝ ∞ g ∧ (∀ x, x.1 ∈ V → valueMatrix M x *ᵥ g x = 0) ∧
      ∀ x, z x = r x.2 • g x := by
  rcases subsingleton_or_nontrivial (Coord c) with sub | nontriv
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, contDiff_const, rfl, contDiff_const,
      fun x _ ↦ Matrix.mulVec_zero _, fun x ↦ ?_⟩
    rw [smul_zero, flat.zero (Subsingleton.elim x.2 0)]
  -- divide with the normal variable first
  let L : Coord c × E →L[ℝ] E × Coord c :=
    (ContinuousLinearMap.snd ℝ (Coord c) E).prod (ContinuousLinearMap.fst ℝ (Coord c) E)
  have flat' : Submersion.Division.FlatAlong (Submersion.Division.over E {0}) (z ∘ L) := by
    intro x hx n
    have zero : (L x).2 = 0 := hx
    rw [L.iteratedFDeriv_comp_right hz x (by simp), flat _ zero]
    rfl
  obtain ⟨r, g, sr, -, zero, -, sg, -, div⟩ :=
    Submersion.Division.parameterized isClosed_singleton (hz.comp L.contDiff) flat'
  have div' (s : E) (y : Coord c) : z (s, y) = r y • g (y, s) := div y s
  refine ⟨r, fun x ↦ g (x.2, x.1), sr, (zero 0).mpr rfl,
    sg.comp (contDiff_snd.prodMk contDiff_fst), ?_, fun x ↦ div' x.1 x.2⟩
  rintro ⟨s, y⟩ hs
  have smooth (y : Coord c) (i : Fin a) (j : Fin b) :
      ContinuousAt (fun y ↦ valueMatrix M (s, y) i j) y :=
    ((smoothNear_value (M i j) ⟨s, hs⟩ y).contDiffAt.continuousAt).comp
      (Continuous.prodMk_right s).continuousAt
  have line : (fun y ↦ valueMatrix M (s, y) *ᵥ g (y, s)) = fun _ ↦ 0 := by
    refine Continuous.ext_on (dense_compl_singleton (0 : Coord c)) ?_ continuous_const
      fun y hy ↦ ?_
    · exact Continuous.matrix_mulVec
        (continuous_pi fun i ↦ continuous_pi fun j ↦
          continuous_iff_continuousAt.mpr fun y ↦ smooth y i j)
        (sg.continuous.comp (Continuous.prodMk_left s))
    · have h := cycle (s, y) hs
      rw [div', Matrix.mulVec_smul] at h
      exact (smul_eq_zero.mp h).resolve_left fun h ↦ hy ((zero y).mp h)
  exact congrFun line y

/-- **Exactness from finite generation.** A homogeneous sequence that is exact over the polynomials
with smooth coefficients is exact over the smooth germs at a point of the zero section if its cycles
there form a finitely generated module. -/
theorem exact_toGerm_zero_of_fg {M : Matrix (Fin a) (Fin b) (Poly V c)}
    {N : Matrix (Fin b) (Fin e) (Poly V c)} (hM : Homogeneous w₀ w₁ M) (hN : Homogeneous w₁ w₂ N)
    (ex : ∀ (V' : Opens E) (le : V' ≤ V),
      Function.Exact (N.map (shrink le)).mulVec (M.map (shrink le)).mulVec) (s₀ : V)
    (fg : (LinearMap.ker (M.map (toGerm s₀ 0)).mulVecLin).FG) :
    Function.Exact (N.map (toGerm s₀ 0)).mulVec (M.map (toGerm s₀ 0)).mulVec := by
  have zero : M * N = 0 := by
    have id {m n : ℕ} (K : Matrix (Fin m) (Fin n) (Poly V c)) : K.map (shrink le_rfl) = K :=
      Matrix.ext fun i j ↦ fibre_ext fun s ↦ fibre_shrink le_rfl s (K i j)
    have exact : Function.Exact N.mulVec M.mulVec := by simpa only [id] using ex V le_rfl
    refine Matrix.ext_of_mulVec_single fun j ↦ ?_
    rw [← Matrix.mulVec_mulVec, exact.apply_apply_eq_zero, Matrix.zero_mulVec]
  -- a cycle is a boundary up to a multiple of a cycle by a germ that vanishes at the point
  have step : LinearMap.ker (M.map (toGerm s₀ 0)).mulVecLin ≤
      LinearMap.range (N.map (toGerm s₀ 0)).mulVecLin ⊔
        vanishingIdeal ((s₀ : E), (0 : Coord c)) •
          LinearMap.ker (M.map (toGerm s₀ 0)).mulVecLin := by
    intro ζ hζ
    obtain ⟨z, hz, eq⟩ := exists_representative ζ
    obtain rfl : (fun i ↦ germAt (hz i)) = ζ := funext eq
    have near := (toGerm_mulVec M s₀ 0 hz (g := fun _ _ ↦ 0) fun _ ↦ .const 0).mp hζ
    obtain ⟨w, z', sw, sz', flat, cycle, split⟩ :=
      exists_flat_correction_of_exact hM hN ex s₀ (SmoothNear.pi_iff.mpr hz) near
    obtain ⟨r, g, sr, r0, sg, hg, div⟩ := cycles_flat_division sz' flat cycle
    have sg' (i : Fin b) : SmoothNear (fun x ↦ g x i) ((s₀ : E), (0 : Coord c)) :=
      .of_contDiff (contDiff_pi.mp sg i)
    have sr' : SmoothNear (fun x : E × Coord c ↦ r x.2) ((s₀ : E), (0 : Coord c)) :=
      .of_contDiff (sr.comp contDiff_snd)
    have boundary := (toGerm_mulVec N s₀ 0 (SmoothNear.pi_iff.mp sw)
      (g := fun x i ↦ z x i - r x.2 * g x i) fun i ↦ (hz i).sub (sr'.mul (sg' i))).mpr (by
        filter_upwards [split] with x hx
        funext i
        rw [hx, div]
        exact (add_sub_cancel_right _ _).symm)
    refine Submodule.mem_sup.mpr ⟨_, ⟨_, boundary⟩, _, Submodule.smul_mem_smul
      ((germAt_mem_vanishingIdeal (hf := sr')).mpr r0)
      (show (fun i ↦ germAt (sg' i)) ∈ LinearMap.ker (M.map (toGerm s₀ 0)).mulVecLin from
        (toGerm_mulVec M s₀ 0 sg' (g := fun _ _ ↦ 0) fun _ ↦ .const 0).mpr ?_), ?_⟩
    · filter_upwards [(isOpen_tube V c).mem_nhds s₀.2] with x hx using hg x hx
    · exact funext fun i ↦ sub_add_cancel (germAt (hz i)) _
  have le := Submodule.le_of_le_smul_of_le_jacobson fg (vanishingIdeal_le_jacobson _) step
  refine fun ζ ↦ ⟨fun hζ ↦ le hζ, ?_⟩
  rintro ⟨η, rfl⟩
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, zero]
  simp

end Resolution
