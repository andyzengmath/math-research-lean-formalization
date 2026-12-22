module

public import HomDescent.FormScale
public import HomDescent.Shifted
public import HomDescent.TensorCompletion
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The generator blocks of a coefficient scale

Each block uses the separated completion in its own form degree. The
coefficient transition extends the identity on smooth elements. A single
family of smoothers for that degree serves every pair of generator degrees.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace HomDescent.FormScale

universe u i j v w

variable {A : Type u} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {b N : ℕ} (F : FormScale D b N)

theorem restrict_bound (q : ℕ) {m n : ℕ} (h : n ≤ m) (x : A) :
    ‖(F.fiber q n).read x‖ ≤ 1 * ‖(F.fiber q m).read x‖ := by
  rw [one_mul, F.fiber_norm, F.fiber_norm]
  exact F.mono q h _

/-- The canonical transition between two completions of one grade. -/
def restrict (q : ℕ) {m n : ℕ} (h : n ≤ m) : (F.fiber q m).E →L[ℂ] (F.fiber q n).E :=
  (F.fiber q m).extend (F.fiber q n).read ⟨1, F.restrict_bound q h⟩

@[simp]
theorem restrict_read (q : ℕ) {m n : ℕ} (h : n ≤ m) (x : A) :
    F.restrict q h ((F.fiber q m).read x) = (F.fiber q n).read x :=
  (F.fiber q m).extend_read (F.fiber q n).read ⟨1, F.restrict_bound q h⟩ x

theorem restrict_self (q r : ℕ) : F.restrict q (le_refl r) = ContinuousLinearMap.id ℂ _ :=
  (F.fiber q r).ext_read (fun x ↦ F.restrict_read q (le_refl r) x)

theorem restrict_comp (q : ℕ) {k m n : ℕ} (h : n ≤ m) (g : m ≤ k) :
    F.restrict q (h.trans g) = (F.restrict q h).comp (F.restrict q g) := by
  apply (F.fiber q k).ext_read
  intro x
  rw [ContinuousLinearMap.comp_apply, F.restrict_read, F.restrict_read, F.restrict_read]

theorem restrict_norm (q : ℕ) {m n : ℕ} (h : n ≤ m) : ‖F.restrict q h‖ ≤ 1 :=
  (F.fiber q m).norm_extend_le (F.fiber q n).read ⟨1, F.restrict_bound q h⟩
    zero_le_one (F.restrict_bound q h)

theorem restrict_dense (q : ℕ) {m n : ℕ} (h : n ≤ m) : DenseRange (F.restrict q h) := by
  refine Dense.mono ?_ (F.fiber q n).dense
  rintro _ ⟨x, rfl⟩
  exact ⟨(F.fiber q m).read x, F.restrict_read q h x⟩

/-- Finitely many source and target fibers with their integer degrees. -/
structure Fibers where
  I : Type i
  J : Type j
  [finiteI : Fintype I]
  [finiteJ : Fintype J]
  a : I → ℤ
  h : J → ℤ
  B : I → Type v
  C : J → Type w
  [bGroup : ∀ s, NormedAddCommGroup (B s)]
  [bSpace : ∀ s, NormedSpace ℂ (B s)]
  [bComplete : ∀ s, CompleteSpace (B s)]
  [cGroup : ∀ t, NormedAddCommGroup (C t)]
  [cSpace : ∀ t, NormedSpace ℂ (C t)]
  [cComplete : ∀ t, CompleteSpace (C t)]

attribute [instance] Fibers.finiteI Fibers.finiteJ Fibers.bGroup Fibers.bSpace Fibers.bComplete
  Fibers.cGroup Fibers.cSpace Fibers.cComplete

variable (P : Fibers.{i,j,v,w})

/-- All generator blocks, with their completed projective tensor products. -/
def shifted : Shifted.{max i j,v,w,u,max u w} where
  I := P.I × Fin (N + 1) × P.J
  B z := P.B z.1
  C z := P.C z.2.2
  E z r := (F.fiber z.2.1.val r).E
  tensor z r := Projective.completion (F.fiber z.2.1.val r).E (P.C z.2.2)
  b := b
  N := N
  source z := P.a z.1
  target z := P.h z.2.2
  form z := z.2.1
  p z {_ _} h := F.restrict z.2.1.val h
  p_self z r := F.restrict_self z.2.1.val r
  p_comp z {_ _ _} h g := F.restrict_comp z.2.1.val h g
  p_norm z {_ _} h := F.restrict_norm z.2.1.val h

theorem shifted_index (z : P.I × Fin (N + 1) × P.J) (n : ℕ) :
    (F.shifted P).index z n = F.index n z.2.1.val := rfl

/-- Assumption 2.1(3) on the unshifted coefficient completions. The estimate
at input level r + 1 measures the error after restriction to r. -/
structure Smoothers where
  t : ∀ q : Fin (N + 1), ℝ → ∀ r, b ≤ r →
    (F.fiber q.val r).E →L[ℂ] (F.fiber q.val (r + 1)).E
  compat : ∀ (q : Fin (N + 1)) (ε : ℝ), 0 < ε → ∀ r (hr : b ≤ r),
    (F.restrict q.val (Nat.le_succ (r + 1))).comp (t q ε (r + 1) (Nat.le.step hr)) =
      (t q ε r hr).comp (F.restrict q.val (Nat.le_succ r))
  small : ∀ (q : Fin (N + 1)) r (hr : b ≤ r), Tendsto (fun ε ↦
    ‖(F.restrict q.val (Nat.le_add_right r 2)).comp (t q ε (r + 1) (Nat.le.step hr)) -
      F.restrict q.val (Nat.le_succ r)‖) (𝓝[>] 0) (𝓝 0)

/-- Only positive parameters enter the block tower, including at the initial level. -/
def smoothing (s : F.Smoothers) : (F.shifted P).Smoothing where
  Param := Set.Ioi (0 : ℝ)
  along := comap Subtype.val (𝓝[>] (0 : ℝ))
  live := by
    apply Filter.comap_neBot
    intro t ht
    obtain ⟨x, hx, hpos⟩ := Filter.nonempty_of_mem (inter_mem ht self_mem_nhdsWithin)
    exact ⟨⟨x, hpos⟩, hx⟩
  t ε z r hr := s.t z.2.1 ε.val r hr
  compat ε z r hr := s.compat z.2.1 ε.val ε.property r hr
  small z r hr := by
    have h : Tendsto (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
        (comap Subtype.val (𝓝[>] 0)) (𝓝[>] 0) := tendsto_comap
    apply ((s.small z.2.1 r hr).comp h).congr'
    exact Eventually.of_forall fun _ ↦ norm_sub_rev _ _

end HomDescent.FormScale
