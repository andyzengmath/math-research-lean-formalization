module

public import HomDescent.Blocks
public import HomDescent.Projective

/-!
# The shifted coefficient and tensor levels

A finite index records the nonzero triples of generator and form degrees.
We retain all coefficient indices, so the smoothing estimate is made at the
unshifted index before it is passed to the tensor and then the Hom block.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace HomDescent

/-- Coefficient transitions, Banach fibers and their completed projective tensors.
The integer `b` is common to all form degrees. -/
structure Shifted.{u,v,w,x,y} where
  I : Type u
  [finite : Fintype I]
  B : I → Type v
  [bGroup : ∀ i, NormedAddCommGroup (B i)]
  [bSpace : ∀ i, NormedSpace ℂ (B i)]
  [bComplete : ∀ i, CompleteSpace (B i)]
  C : I → Type w
  [cGroup : ∀ i, NormedAddCommGroup (C i)]
  [cSpace : ∀ i, NormedSpace ℂ (C i)]
  [cComplete : ∀ i, CompleteSpace (C i)]
  E : I → ℕ → Type x
  [eGroup : ∀ i r, NormedAddCommGroup (E i r)]
  [eSpace : ∀ i r, NormedSpace ℂ (E i r)]
  [eComplete : ∀ i r, CompleteSpace (E i r)]
  tensor : ∀ i r, Projective.{x,w,y} (E i r) (C i)
  b : ℕ
  N : ℕ
  source : I → ℤ
  target : I → ℤ
  form : I → Fin (N + 1)
  p : ∀ i {m n}, n ≤ m → E i m →L[ℂ] E i n
  p_self : ∀ i r, p i (le_refl r) = ContinuousLinearMap.id ℂ _
  p_comp : ∀ i {k m n} (h : n ≤ m) (g : m ≤ k), p i (h.trans g) = (p i h).comp (p i g)
  p_norm : ∀ i {m n} (h : n ≤ m), ‖p i h‖ ≤ 1

attribute [instance] Shifted.finite Shifted.bGroup Shifted.bSpace Shifted.bComplete
  Shifted.cGroup Shifted.cSpace Shifted.cComplete Shifted.eGroup Shifted.eSpace Shifted.eComplete

namespace Shifted

variable (A : Shifted)

/-- The coefficient index for form degree `q` at level `b + N + n`. -/
def index (i : A.I) (n : ℕ) := A.b + (A.N - (A.form i).val) + n

theorem index_eq (i : A.I) (n) :
    A.index i n = A.b + A.N + n - (A.form i).val := by
  have := (A.form i).isLt
  unfold index
  omega

theorem base_le (i : A.I) (n) : A.b ≤ A.index i n := by
  unfold index
  omega

/-- A nonzero term raising form degree by `k` has the same coefficient index
on moving the output up `k` levels. Its input index is at least `b + k`. -/
theorem gain (i i' : A.I) (n k : ℕ) (h : (A.form i').val = (A.form i).val + k) :
    A.index i' (n + k) = A.index i n ∧ A.b + k ≤ A.index i n := by
  have := (A.form i').isLt
  unfold index
  omega

theorem index_mono (i : A.I) {m n} (h : n ≤ m) : A.index i n ≤ A.index i m :=
  Nat.add_le_add_left h _

/-- Equation (3.1) on the whole tail beginning at the common threshold. -/
def blocks : Blocks where
  I := A.I
  B := A.B
  Y i n := (A.tensor i (A.index i n)).X
  source := A.source
  target := A.target
  form i := (A.form i).val
  p i {m n} h := (A.tensor i (A.index i m)).map (A.tensor i (A.index i n))
    (A.p i (A.index_mono i h))
  p_self i n x := by
    rw [A.p_self, Projective.map_id]
    rfl
  p_comp i {k m n} h g x := by
    rw [A.p_comp i (A.index_mono i h) (A.index_mono i g)]
    exact DFunLike.congr_fun
      ((A.tensor i (A.index i k)).map_comp (A.tensor i (A.index i m))
        (A.tensor i (A.index i n)) (A.p i (A.index_mono i h))
        (A.p i (A.index_mono i g))).symm x
  p_norm i {m n} h :=
    ((A.tensor i (A.index i m)).norm_map_le (A.tensor i (A.index i n))
      (A.p i (A.index_mono i h))).trans (A.p_norm i (A.index_mono i h))

/-- The compatible degreewise smoothers of Assumption 2.1(3). -/
structure Smoothing where
  Param : Type
  along : Filter Param
  live : along.NeBot
  t : Param → ∀ i r, A.b ≤ r → A.E i r →L[ℂ] A.E i (r + 1)
  compat : ∀ e i r (h : A.b ≤ r),
    (A.p i (Nat.le_succ (r + 1))).comp (t e i (r + 1) (Nat.le.step h)) =
      (t e i r h).comp (A.p i (Nat.le_succ r))
  small : ∀ i r (h : A.b ≤ r), Tendsto (fun e ↦
    ‖A.p i (Nat.le_succ r) - (A.p i (Nat.le_add_right r 2)).comp
      (t e i (r + 1) (Nat.le.step h))‖) along (𝓝 0)

variable {A} (s : A.Smoothing)

def Smoothing.onTensor (e : s.Param) (i : A.I) (r) (h : A.b ≤ r) :
    (A.tensor i r).X →L[ℂ] (A.tensor i (r + 1)).X :=
  (A.tensor i r).map (A.tensor i (r + 1)) (s.t e i r h)

theorem Smoothing.tensor_compat (e : s.Param) (i : A.I) (r) (h : A.b ≤ r) :
    ((A.tensor i (r + 2)).map (A.tensor i (r + 1)) (A.p i (Nat.le_succ (r + 1)))).comp
        (s.onTensor e i (r + 1) (Nat.le.step h)) =
      (s.onTensor e i r h).comp
        ((A.tensor i (r + 1)).map (A.tensor i r) (A.p i (Nat.le_succ r))) := by
  rw [onTensor, onTensor, ← Projective.map_comp, ← Projective.map_comp, s.compat]

theorem Smoothing.tensor_small (i : A.I) (r) (h : A.b ≤ r) :
    Tendsto (fun e ↦
      ‖(A.tensor i (r + 1)).map (A.tensor i r) (A.p i (Nat.le_succ r)) -
        ((A.tensor i (r + 2)).map (A.tensor i r) (A.p i (Nat.le_add_right r 2))).comp
          (s.onTensor e i (r + 1) (Nat.le.step h))‖) s.along (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun e ↦ ?_) (s.small i r h)
  rw [onTensor, ← Projective.map_comp, ← Projective.map_sub]
  exact Projective.norm_map_le _ _ _

/-- At every block only the stipulated coefficient loss is used. -/
def Smoothing.onBlocks : A.blocks.Smooth where
  Param := s.Param
  along := s.along
  live := s.live
  t e i n := s.onTensor e i (A.index i n) (A.base_le i n)
  compat e i n x := DFunLike.congr_fun
    (s.tensor_compat e i (A.index i n) (A.base_le i n)) x
  small i n := s.tensor_small i (A.index i n) (A.base_le i n)

end Shifted
end HomDescent
