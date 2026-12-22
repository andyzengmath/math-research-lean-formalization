module

public import Submersion.Interval.Dense
public import Submersion.Interval.Lifting
public import Submersion.Interval.Sobolev

/-!
# Restricting the evaluation operators to the parameter span

Different compact intervals can give different evaluations on the ambient
space. They agree on the span of all parameter vectors. Projection onto
its closure makes the kernel identity hold on the entire Hilbert space.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {I : Set ℝ} {Y : Set P} {Γ : P → H}

def baseJet (u : ℝ × P → ℝ) : ℕ → ℝ × P → ℝ
  | 0 => u
  | n+1 => dx (baseJet u n)

theorem smooth_baseJet (op : IsOpen I) (yo : IsOpen Y) {u : ℝ × P → ℝ}
    (s : ContDiffOn ℝ ∞ u (I ×ˢ Y)) (n : ℕ) :
    ContDiffOn ℝ ∞ (baseJet u n) (I ×ˢ Y) := by
  induction n with
  | zero => exact s
  | succ _ ih => exact smooth_dx op yo ih

/-- On a neighborhood of each base point there is a uniform bound on
the cost of each evaluation. No dependence on y is permitted. -/
def Readable (I : Set ℝ) (Y : Set P) (Γ : P → H) (u : ℝ × P → ℝ) : Prop :=
  ∀ x ∈ I, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t in 𝓝 x, ∃ ℓ : H →L[ℝ] ℝ, ‖ℓ‖ ≤ K ∧
    ∀ y ∈ Y, ℓ (Γ y) = u (t,y)

def paramSpan (Y : Set P) (Γ : P → H) := Submodule.span ℝ (Γ '' Y)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem Readable.choose {u : ℝ × P → ℝ} (h : Readable I Y Γ u) (op : IsOpen I) :
    ∃ L : ℝ → H →L[ℝ] ℝ, (∀ x ∈ I, ∀ y ∈ Y, L x (Γ y) = u (x,y)) ∧
      ∀ x ∈ I, ∃ K : ℝ, 0 ≤ K ∧
        ∀ᶠ t in 𝓝 x, ∀ v ∈ paramSpan Y Γ, ‖L t v‖ ≤ K * ‖v‖ := by
  classical
  have ex (x : ℝ) : ∃ ℓ : H →L[ℝ] ℝ, x ∈ I → ∀ y ∈ Y, ℓ (Γ y) = u (x,y) := by
    by_cases hx : x ∈ I
    · obtain ⟨_, _, he⟩ := h x hx
      obtain ⟨l, _, e⟩ := he.self_of_nhds
      exact ⟨l, fun _ ↦ e⟩
    · exact ⟨0, fun m ↦ (hx m).elim⟩
  choose L val using ex
  refine ⟨L, val, fun x hx ↦ ?_⟩
  obtain ⟨K, p, near⟩ := h x hx
  refine ⟨K, p, ?_⟩
  filter_upwards [near, op.eventually_mem hx] with t ht hit
  obtain ⟨l, le, e⟩ := ht
  have gen : EqOn (L t).toLinearMap l.toLinearMap (Γ '' Y) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (val t hit y hy).trans (e y hy).symm
  intro v hv
  have eq : L t v = l v := LinearMap.eqOn_span gen hv
  rw [eq]
  exact (l.le_opNorm v).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))

theorem derivative_on_span (op : IsOpen I) (yo : IsOpen Y) {u : ℝ × P → ℝ}
    (s : ContDiffOn ℝ ∞ u (I ×ˢ Y)) {L : ℕ → ℝ → H →L[ℝ] ℝ}
    (value : ∀ n x, x ∈ I → ∀ y ∈ Y, L n x (Γ y) = baseJet u n (x,y))
    (n : ℕ) (x : ℝ) (hx : x ∈ I) (v : H) (hv : v ∈ paramSpan Y Γ) :
    HasDerivAt (fun t ↦ L n t v) (L (n+1) x v) x := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, hy, rfl⟩ := hw
    rw [value (n+1) x hx y hy, baseJet]
    exact (dx_at op yo (smooth_baseJet op yo s n) hx hy).congr_of_eventuallyEq
      ((op.eventually_mem hx).mono fun t ht ↦ value n t ht y hy)
  | zero => simpa using (hasDerivAt_const x (0 : ℝ))
  | add a b _ _ ha hb => simpa only [map_add] using ha.fun_add hb
  | smul c a _ ha => simpa only [map_smul, smul_eq_mul] using ha.const_mul c

variable [CompleteSpace H] {p q : ℕ} {A : Fin p → Fin q → ℝ → ℝ} {B : Fin q → ℝ × P → ℝ}

theorem code_of_readable (op : IsOpen I) (yo : IsOpen Y) (rel : Relation I Y A B)
    (smooth : ContDiffOn ℝ ∞ Γ Y)
    (data : ∀ i n, Readable I Y Γ (baseJet (B i) n)) : Nonempty (Code I Y A B) := by
  choose L val bound using fun i n ↦ (data i n).choose op
  let M := paramSpan Y Γ
  let X (x : ℝ) (i : Fin q) := projected M (L i) 0 x
  refine ⟨{ H := H, X := X, Γ := Γ, param := smooth, smooth := ?_, kernel := ?_, recover := ?_ }⟩
  · apply contDiffOn_pi.mpr
    intro i
    exact projected_smooth M op (derivative_on_span op yo (rel.family i) (val i)) (bound i) 0
  · intro x hx v i
    let f : H →ₗ[ℝ] ℝ := ∑ j, A i j x • (L j 0 x).toLinearMap
    have calcF (u : H) : f u = ∑ j, A i j x * L j 0 x u := by
      unfold f
      rw [LinearMap.sum_apply]
      rfl
    have onM : M ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      change f (Γ y) = 0
      rw [calcF]
      simp_rw [fun j ↦ val j 0 x hx y hy]
      exact rel.zero (x,y) ⟨hx,hy⟩ i
    have cf : Continuous f := by
      simp_rw [show ⇑f = _ from funext calcF]
      exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (L j 0 x).continuous
    have closed : IsClosed (LinearMap.ker f : Set H) := isClosed_eq cf continuous_const
    have into := M.topologicalClosure_minimal onM closed
    have e := LinearMap.mem_ker.mp (into (M.topologicalClosure.starProjection_apply_mem v))
    rw [calcF] at e
    exact e
  · intro z hz i
    have mem : Γ z.2 ∈ M := Submodule.subset_span (mem_image_of_mem Γ hz.2)
    have e := Submodule.starProjection_eq_self_iff.mpr (M.le_topologicalClosure mem)
    change B i z = L i 0 z.1 (M.topologicalClosure.starProjection (Γ z.2))
    rw [e, val i 0 _ hz.1 _ hz.2]
    rfl

end Submersion.Interval
