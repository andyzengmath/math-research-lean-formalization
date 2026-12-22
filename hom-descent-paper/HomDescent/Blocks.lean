module

public import HomDescent.Limit
public import HomDescent.Regularize

/-!
# Finite families of operator blocks

An index records a source generator degree, a form degree and a target
generator degree. Its range is the coefficient tensor at the shifted level.
We use the equivalent maximum norm for the finite product, including the
empty product. All maps on a level act on arbitrary bounded operators.
-/

@[expose] public section

noncomputable section
open Filter Topology

namespace HomDescent

/-- Source Banach spaces and the towers of output Banach spaces in (3.1). -/
structure Blocks where
  I : Type*
  [finite : Fintype I]
  B : I → Type*
  [sourceGroup : ∀ i, NormedAddCommGroup (B i)]
  [sourceSpace : ∀ i, NormedSpace ℂ (B i)]
  [sourceComplete : ∀ i, CompleteSpace (B i)]
  Y : I → ℕ → Type*
  [rangeGroup : ∀ i n, NormedAddCommGroup (Y i n)]
  [rangeSpace : ∀ i n, NormedSpace ℂ (Y i n)]
  [rangeComplete : ∀ i n, CompleteSpace (Y i n)]
  source : I → ℤ
  target : I → ℤ
  form : I → ℕ
  p : ∀ i {m n}, n ≤ m → Y i m →L[ℂ] Y i n
  p_self : ∀ i n x, p i (le_refl n) x = x
  p_comp : ∀ i {k m n} (h : n ≤ m) (g : m ≤ k) x, p i h (p i g x) = p i (h.trans g) x
  p_norm : ∀ i {m n} (h : n ≤ m), ‖p i h‖ ≤ 1

attribute [instance] Blocks.finite Blocks.sourceGroup Blocks.sourceSpace Blocks.sourceComplete
  Blocks.rangeGroup Blocks.rangeSpace Blocks.rangeComplete

namespace Blocks

variable (B : Blocks)

abbrev X (n : ℕ) := ∀ i, B.B i →L[ℂ] B.Y i n

def degree (i : B.I) : ℤ := B.form i + B.target i - B.source i

/-- Blockwise postcomposition. -/
def post {m n : ℕ} (v : ∀ i, B.Y i m →L[ℂ] B.Y i n) : B.X m →L[ℂ] B.X n :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.compL ℂ (B.B i) _ _ (v i)).comp (ContinuousLinearMap.proj i)

theorem post_apply {m n} (v : ∀ i, B.Y i m →L[ℂ] B.Y i n) (f : B.X m) (i) :
    B.post v f i = (v i).comp (f i) := rfl

theorem post_norm {m n} {v : ∀ i, B.Y i m →L[ℂ] B.Y i n}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ i, ‖v i‖ ≤ δ) : ‖B.post v‖ ≤ δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hδ fun f ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hδ (norm_nonneg f))).mpr fun i ↦ ?_
  exact ((v i).opNorm_comp_le (f i)).trans
    (mul_le_mul (h i) (norm_le_pi_norm f i) (norm_nonneg _) hδ)

/-- The level transitions act only on the range of each operator. -/
def down {m n} (h : n ≤ m) : B.X m →L[ℂ] B.X n := B.post (fun i ↦ B.p i h)

theorem down_apply {m n} (h : n ≤ m) (x : B.X m) (i) (y : B.B i) :
    B.down h x i y = B.p i h (x i y) := rfl

/-- Only blocks of total degree `k` can be nonzero. -/
def grade (n : ℕ) (k : ℤ) : Submodule ℂ (B.X n) where
  carrier := {f | ∀ i, B.degree i ≠ k → f i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by
    change x i + y i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' c f hf i hi := by
    change c • f i = 0
    rw [hf i hi, smul_zero]

theorem grade_closed (n k) : IsClosed (B.grade n k : Set (B.X n)) := by
  have e : (B.grade n k : Set (B.X n)) =
      ⋂ i, ⋂ (_ : B.degree i ≠ k), {f : B.X n | f i = 0} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    rfl
  rw [e]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply i) continuous_const

theorem post_grade {m n} (v : ∀ i, B.Y i m →L[ℂ] B.Y i n) {k} {x : B.X m}
    (hx : x ∈ B.grade m k) : B.post v x ∈ B.grade n k := by
  intro i hi
  rw [post_apply, hx i hi]
  ext
  exact map_zero (v i)

/-- The full Hom differential at the Banach levels. -/
structure Differential where
  d : ∀ n, B.X n →L[ℂ] B.X n
  square : ∀ n x, d n (d n x) = 0
  degree : ∀ n k x, x ∈ B.grade n k → d n x ∈ B.grade n (k + 1)
  compat : ∀ {m n} (h : n ≤ m) x, d n (B.down h x) = B.down h (d m x)

variable {B} (D : B.Differential)

/-- The tower on the full operator spaces, with the usual cochain grading. -/
def Differential.tower : Tower where
  X := B.X
  C n := ⟨B.grade n, B.grade_closed n, D.d n, D.square n, D.degree n⟩
  down := B.down
  down_self n x := by
    ext i v
    exact B.p_self i n (x i v)
  down_comp h g x := by
    ext i v
    exact B.p_comp i h g (x i v)
  contract h x := by
    have h₁ : ‖B.down h‖ ≤ 1 := B.post_norm zero_le_one fun i ↦ B.p_norm i h
    exact ((B.down h).le_opNorm x).trans
      ((mul_le_mul_of_nonneg_right h₁ (norm_nonneg x)).trans_eq (one_mul _))
  down_chain := D.compat
  down_degree h k x hx := by
    rw [add_zero]
    exact B.post_grade _ hx

variable (B)

/-- Coefficient smoothing after tensoring, before passing to operators. -/
structure Smooth where
  Param : Type
  along : Filter Param
  live : along.NeBot
  t : Param → ∀ i n, B.Y i n →L[ℂ] B.Y i (n + 1)
  compat : ∀ e i n x,
    B.p i (Nat.le_succ (n + 1)) (t e i (n + 1) x) = t e i n (B.p i (Nat.le_succ n) x)
  small : ∀ i n, Tendsto (fun e ↦ ‖B.p i (Nat.le_succ n) -
    (B.p i (Nat.le_add_right n 2)).comp (t e i (n + 1))‖) along (𝓝 0)

variable {B} (s : B.Smooth)

/-- A simultaneous operator norm estimate also covers a zero space or an empty product. -/
theorem Smooth.post_small (n : ℕ) :
    Tendsto (fun e ↦ ‖B.down (Nat.le_succ n) - (B.down (Nat.le_succ n)).comp
      ((B.down (Nat.le_succ (n + 1))).comp (B.post fun i ↦ s.t e i (n + 1)))‖)
      s.along (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have h := half_pos hε
  have bound := eventually_all.mpr fun i ↦ (s.small i n).eventually (gt_mem_nhds h)
  refine bound.mono fun e he ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_lt]
  let err (i : B.I) := B.p i (Nat.le_succ n) -
    (B.p i (Nat.le_add_right n 2)).comp (s.t e i (n + 1))
  have equality : B.down (Nat.le_succ n) - (B.down (Nat.le_succ n)).comp
      ((B.down (Nat.le_succ (n + 1))).comp (B.post fun i ↦ s.t e i (n + 1))) =
      B.post err := by
    ext x i v
    change B.p i (Nat.le_succ n) (x i v) -
      B.p i (Nat.le_succ n) (B.p i (Nat.le_succ (n + 1)) (s.t e i _ (x i v))) =
      B.p i (Nat.le_succ n) (x i v) - B.p i (Nat.le_add_right n 2) (s.t e i _ (x i v))
    rw [B.p_comp]
  rw [equality]
  refine ⟨(neg_lt_zero.mpr hε).trans_le (norm_nonneg (B.post err)), ?_⟩
  exact lt_of_le_of_lt (B.post_norm (v := err) h.le fun i ↦ (he i).le) (half_lt_self hε)

/-- Postcomposition transfers smoothing from coefficient blocks to all bounded operators. -/
def Smooth.onOperators (D : B.Differential) : D.tower.Smoothing where
  Param := s.Param
  along := s.along
  live := s.live
  t e n := B.post fun i ↦ s.t e i n
  degree e n k x hx := by
    rw [add_zero]
    exact B.post_grade _ hx
  compat e n x := by
    funext i
    exact ContinuousLinearMap.ext fun v ↦ s.compat e i n (x i v)
  small := s.post_small

variable (B)

/-- The output part of a smooth operator block is a compatible tuple. -/
def output (i : B.I) : Submodule ℂ (∀ n, B.Y i n) where
  carrier := {x | ∀ n, B.p i (Nat.le_succ n) (x (n + 1)) = x n}
  zero_mem' n := map_zero (B.p i (Nat.le_succ n))
  add_mem' hx hy n := (map_add (B.p i (Nat.le_succ n)) _ _).trans
    (congrArg₂ (· + ·) (hx n) (hy n))
  smul_mem' c _ hx n := (map_smul (B.p i (Nat.le_succ n)) c _).trans
    (congrArg (c • ·) (hx n))

def outputEval (i : B.I) (n : ℕ) : B.output i →L[ℂ] B.Y i n :=
  (ContinuousLinearMap.proj n).comp (B.output i).subtypeL

abbrev Operators := ∀ i, B.B i →L[ℂ] B.output i

variable {B}

/-- Taking a limit of operators means taking their limit on each vector. -/
def Differential.toOperators (x : D.tower.limit) : B.Operators := fun i ↦
  (ContinuousLinearMap.pi fun n ↦ x.val n i).codRestrict (B.output i)
    fun v n ↦ congrArg (fun f : B.X n ↦ f i v) (x.property n)

def Differential.ofOperators (f : B.Operators) : D.tower.limit :=
  ⟨fun n i ↦ (B.outputEval i n).comp (f i), fun n ↦ by
    funext i
    exact ContinuousLinearMap.ext fun v ↦ (f i v).property n⟩

/-- The operator assertion of Lemma 3.1, simultaneously for all the blocks. -/
def Differential.operatorEquiv : D.tower.limit ≃ₗ[ℂ] B.Operators where
  toFun := D.toOperators
  invFun := D.ofOperators
  left_inv x := by
    apply D.tower.ext_limit
    intro r
    funext i
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  right_inv f := by
    funext i
    apply ContinuousLinearMap.ext
    intro x
    exact Subtype.ext (funext fun n ↦ rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Differential.operator_eval (x : D.tower.limit) (n : ℕ) (i : B.I) :
    (B.outputEval i n).comp (D.operatorEquiv x i) = x.val n i :=
  ContinuousLinearMap.ext fun _ ↦ rfl

/-- The topology is exactly convergence in each block operator seminorm. -/
theorem Differential.tendsto_iff {α : Type*} {l : Filter α}
    {f : α → D.tower.limit} {x : D.tower.limit} :
    Tendsto f l (𝓝 x) ↔ ∀ n i, Tendsto
      (fun a ↦ (B.outputEval i n).comp (D.operatorEquiv (f a) i))
      l (𝓝 ((B.outputEval i n).comp (D.operatorEquiv x i))) := by
  simp only [D.operator_eval]
  rw [tendsto_subtype_rng]
  change Tendsto (fun a ↦ (f a).val) l (𝓝 (x.val : ∀ n, B.X n)) ↔ _
  rw [tendsto_pi_nhds]
  exact forall_congr' fun n ↦ tendsto_pi_nhds

end Blocks
end HomDescent
