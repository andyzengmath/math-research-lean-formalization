module

public import HomDescent.FreeTower

/-!
# Reading smooth Hom operators in the free tower

Evaluate a smooth operator on the generators, then project its values
to each completed target. On a homogeneous operator the resulting block
agrees with balanced scalar extension. This determines its degree and its
values on every projected vector.
-/

@[expose] public section

noncomputable section
namespace HomDescent.FreeTower

universe w

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {Obj : Type*}

/-- Balanced extensions of the source and target down the tower, with
compatible generator vectors and target readings. -/
structure VectorTower (W : FreeTower) (S : HomCoordinates Obj D) (U V : Obj) where
  coeff : ∀ n, CoefficientProjection D (W.L.coeff n)
  src : ∀ n, GradedExtension.{w} (coeff n).coeff (S.conn U) (W.L.src n)
  tgt : ∀ n, GradedExtension.{w} (coeff n).coeff (S.conn V) (W.L.tgt n)
  src_chain : ∀ n x, (W.L.src n).d ((src n).vector x) = (src n).vector ((S.conn U).d x)
  tgt_chain : ∀ n y, (W.L.tgt n).d ((tgt n).vector y) = (tgt n).vector ((S.conn V).d y)
  gen : W.G.B →L[ℂ] S.Space U
  gen_eq : ∀ n b, (src n).vector (gen b) = W.X.gen n b
  compat : ∀ n y, (W.G.tensor (n + 1)).map (W.G.tensor n) (W.G.p n)
    ((W.X.out (n + 1)).symm ((tgt (n + 1)).vector y)) = (W.X.out n).symm ((tgt n).vector y)

namespace VectorTower

variable {W : FreeTower} {S : HomCoordinates Obj D} {U V : Obj} (P : W.VectorTower S U V)

/-- Projection to completed target tensor coordinates. -/
def value (n : ℕ) : S.Space V →L[ℂ] (W.G.tensor n).X :=
  (W.X.out n).symm.toContinuousLinearMap.comp (P.tgt n).vector

/-- Read a cochain on the smooth generators at level `n`. -/
def block (n : ℕ) : S.E U V →ₗ[ℂ] W.tower.X n where
  toFun f := W.ofReading n ((P.tgt n).vector.comp ((S.eval U V f).comp P.gen))
  map_add' _ _ := by
    rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add]
  map_smul' _ _ := by
    rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      map_smul, RingHom.id_apply]

theorem operator_block_generator (n : ℕ) (f : S.E U V) (b : W.G.B) :
    W.operator n (P.block n f) (W.X.gen n b) = (P.tgt n).vector (S.eval U V f (P.gen b)) :=
  W.ofReading_apply n ((P.tgt n).vector.comp ((S.eval U V f).comp P.gen)) b

theorem op_block (n : ℕ) (f : S.E U V) (b : W.G.B) :
    W.G.op n (P.block n f) b = P.value n (S.eval U V f (P.gen b)) := by
  apply (W.X.out n).injective
  rw [← W.operator_generator, P.operator_block_generator]
  exact ((W.X.out n).apply_symm_apply _).symm

/-- The balanced extension and the block have the same generator readings. -/
theorem block_homogeneous (n : ℕ) (i : ℤ) (f : S.E U V) (hf : f ∈ (S.cochain U V).grade i) :
    P.block n f ∈ (W.tower.C n).grade i ∧
      ∀ x, W.operator n (P.block n f) ((P.src n).vector x) =
        (P.tgt n).vector (S.eval U V f x) := by
  let u : (S.conn U).hom (S.conn V) i := ⟨S.eval U V f, S.eval_mem_iff.mpr hf⟩
  let t := (P.src n).extend (P.tgt n) (P.coeff n).grade u
  let z : W.A.blocks.grade n i := (W.L.coord n i).symm t
  have hz : W.operator n z.val = t.val := by
    rw [W.operator_grade]
    exact congrArg Subtype.val ((W.L.coord n i).apply_symm_apply t)
  have hv (x : S.Space U) : t.val ((P.src n).vector x) = (P.tgt n).vector (S.eval U V f x) :=
    (P.src n).extend_vector (P.tgt n) (P.coeff n).grade u x
  have he : P.block n f = z.val := by
    apply W.eq_of_generator
    intro b
    rw [P.operator_block_generator, hz, ← P.gen_eq, hv]
  rw [he]
  exact ⟨z.property, fun x ↦ by rw [hz, hv]⟩

theorem block_grade (n : ℕ) (i : ℤ) (f : S.E U V) (hf : f ∈ (S.cochain U V).grade i) :
    P.block n f ∈ (W.tower.C n).grade i :=
  (P.block_homogeneous n i f hf).1

theorem operator_block (n : ℕ) (f : S.E U V) (x : S.Space U) :
    W.operator n (P.block n f) ((P.src n).vector x) = (P.tgt n).vector (S.eval U V f x) := by
  revert f
  refine S.on_grades (U := U) (V := V) ?_ ?_ ?_
  · intro i f hf
    exact (P.block_homogeneous n i f hf).2 x
  · simp only [map_zero, zero_apply]
  · intro f g hf hg
    simp only [map_add, add_apply, hf, hg]

theorem block_compat (n : ℕ) (f : S.E U V) :
    W.tower.ρ n (P.block (n + 1) f) = P.block n f := by
  apply (W.G.op n).injective
  apply ContinuousLinearMap.ext
  intro b
  rw [W.G.transition, Projective.post_apply, ContinuousLinearMap.comp_apply, P.op_block, P.op_block]
  exact P.compat n (S.eval U V f (P.gen b))

/-- Projected smooth vectors determine the completed operator by density. -/
theorem block_ext (n : ℕ) {u v : W.tower.X n}
    (h : ∀ x, W.operator n u ((P.src n).vector x) = W.operator n v ((P.src n).vector x)) :
    u = v := by
  apply W.operator_injective n
  have dense := (P.src n).toBalancedExtension.dense (P.coeff n).dense
  exact ContinuousLinearMap.ext (congrFun (dense.equalizer
    (W.operator n u).continuous (W.operator n v).continuous (funext h)))

theorem block_chain (n : ℕ) (f : S.E U V) :
    (W.tower.C n).d (P.block n f) = P.block n ((S.cochain U V).d f) := by
  revert f
  refine S.on_grades (U := U) (V := V) ?_ ?_ ?_
  · intro i f hf
    apply P.block_ext n
    intro x
    rw [W.operator_d n i _ (P.block_grade n i f hf), Curved.Connection.homD_apply,
      P.operator_block, P.tgt_chain, P.src_chain, P.operator_block, P.operator_block,
      S.eval_d hf, Curved.Connection.homD_apply, map_sub, map_smul]
  · simp only [map_zero]
  · intro f g hf hg
    simp only [map_add, hf, hg]

/-- The compatible readings form a linear map to the inverse limit. -/
def read : S.E U V →ₗ[ℂ] W.tower.limit :=
  LinearMap.codRestrict W.tower.limit (LinearMap.pi P.block) fun f n ↦ P.block_compat n f

theorem eval_read (n : ℕ) (f : S.E U V) :
    W.tower.eval n (P.read f) = P.block n f := rfl

theorem read_grade (i : ℤ) (x : S.E U V) (hx : x ∈ (S.cochain U V).grade i) :
    P.read x ∈ W.tower.limitC.grade i :=
  W.tower.mem_limitGrade.mpr fun n ↦ P.block_grade n i x hx

theorem read_chain (f : S.E U V) :
    W.tower.limitC.d (P.read f) = P.read ((S.cochain U V).d f) := by
  apply W.tower.ext_limit
  intro n
  rw [W.tower.eval_d, P.eval_read, P.eval_read, P.block_chain]

end VectorTower
end HomDescent.FreeTower
