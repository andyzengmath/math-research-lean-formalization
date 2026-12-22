module

public import HomDescent.CornerDescent

/-!
# The Hom topology of a strict summand

On the actual homogeneous module maps, each pair of splittings gives an
insertion into a free Hom space. Composing on the two sides takes one
insertion to another. These changes are continuous at each Banach level
and on the inverse limit, so the induced topologies agree.
-/

@[expose] public section

noncomputable section
namespace HomDescent

variable {A : Type*} [Ring A] [Algebra ℂ A] [TopologicalSpace A]
  {D : Curved.Coefficients A} {Obj : Type*}
  {M R : Type*}
  [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] [ContinuousConstSMul ℂ M]
  [AddCommGroup R] [Module ℂ R] [TopologicalSpace R]
  [IsTopologicalAddGroup R] [ContinuousConstSMul ℂ R]

namespace HomCoordinates

variable (S : HomCoordinates Obj D) {U V U' V' : Obj}

/-- Precompose and postcompose by two fixed degree-zero module maps. -/
def composeFixed (g : (S.conn U').hom (S.conn U) 0) (h : (S.conn V).hom (S.conn V') 0) :
    S.E U V →ₗ[ℂ] S.E U' V' :=
  let src := LinearCorner.encode (H := S) g
  let tgt := LinearCorner.encode (H := S) h
  (S.comp (U := U') (V := V) (W := V') tgt).comp
    ((S.comp (U := U') (V := U) (W := V)).flip src)

theorem eval_composeFixed (g : (S.conn U').hom (S.conn U) 0)
    (h : (S.conn V).hom (S.conn V') 0) (x : S.E U V) (z : S.Space U') :
    S.eval U' V' (S.composeFixed g h x) z = h.val (S.eval U V x (g.val z)) := by
  simp only [composeFixed, LinearMap.comp_apply, LinearMap.flip_apply, S.eval_comp,
    LinearCorner.eval_encoded, ContinuousLinearMap.comp_apply]

variable {X : Curved.Connection D M} {Y : Curved.Connection D R}
  (s : Curved.ClosedRetract X (S.conn U)) (t : Curved.ClosedRetract Y (S.conn V))
  (s' : Curved.ClosedRetract X (S.conn U')) (t' : Curved.ClosedRetract Y (S.conn V'))

/-- Read a genuine homogeneous module map on the ambient generators. -/
def cornerReading (d : ℤ) (f : X.hom Y d) : S.E U V :=
  (S.realization.encode S.identifies (P := U) (R := V) (i := d) (s.homIncl t d f)).val

theorem eval_cornerReading (d : ℤ) (f : X.hom Y d) (z : S.Space U) :
    S.eval U V (S.cornerReading s t d f) z = t.incl (f.val (s.retr z)) :=
  DFunLike.congr_fun (S.realization.eval_encode S.identifies
    (P := U) (R := V) (i := d) (s.homIncl t d f)) z

abbrev cornerTopology (d : ℤ) : TopologicalSpace (X.hom Y d) :=
  TopologicalSpace.induced (S.cornerReading s t d) (S.homTopology U V)

/-- Pass from the second ambient module through the common summand to the first. -/
def throughSummand : (S.conn U').hom (S.conn U) 0 :=
  ⟨s.incl.comp s'.retr, (S.conn U').hom_comp X (S.conn U) s.incl_mem s'.retr_mem⟩

theorem cornerTopology_le (d : ℤ)
    (hc : Continuous (S.composeFixed (S.throughSummand s s') (S.throughSummand t' t))) :
    S.cornerTopology s t d ≤ S.cornerTopology s' t' d := by
  have eq : ⇑(S.composeFixed (S.throughSummand s s') (S.throughSummand t' t)) ∘
      S.cornerReading s t d = S.cornerReading s' t' d := by
    funext f
    apply S.faithful U' V'
    apply ContinuousLinearMap.ext
    intro z
    rw [Function.comp_apply, S.eval_composeFixed, S.eval_cornerReading, S.eval_cornerReading]
    change t'.incl (t.retr (t.incl (f.val (s.retr (s.incl (s'.retr z)))))) = _
    rw [s.split, t.split]
  have le := induced_mono (g := S.cornerReading s t d) hc.le_induced
  rw [induced_compose, eq] at le
  exact le

end HomCoordinates

/-- In each degree, evaluation pulls the corner topology back to the cochain subtype topology. -/
theorem SplitFamily.induced_onDegree {S : HomCoordinates Obj D} {I : Type*}
    (H : SplitFamily S I) (i j : I) (d : ℤ) :
    TopologicalSpace.induced (H.coordinates.realization.onDegree i j d)
      (S.cornerTopology (H.split i) (H.split j) d) =
      (inferInstance : TopologicalSpace ((H.cochain i j).grade d)) := by
  have eq : S.cornerReading (H.split i) (H.split j) d ∘
      ⇑(H.coordinates.realization.onDegree i j d) =
      fun x : (H.cochain i j).grade d ↦ x.val.val := by
    funext x
    apply S.faithful (H.ambient i) (H.ambient j)
    apply ContinuousLinearMap.ext
    intro z
    erw [Function.comp_apply, S.eval_cornerReading]
    exact DFunLike.congr_fun (H.eval_insert i j x.val) z
  unfold HomCoordinates.cornerTopology
  erw [induced_compose, eq]
  exact (induced_compose (tγ := S.homTopology (H.ambient i) (H.ambient j))
    (f := fun x : (H.cochain i j).grade d ↦ x.val)
    (g := fun x : H.corner i j ↦ x.val)).symm

/-- Scalar extension commutes with both fixed compositions on total Hom. -/
theorem BalancedFamily.change_composeFixed {K : Type*} [Ring K] [Algebra ℂ K]
    [TopologicalSpace K] {D' : Curved.Coefficients K}
    {S : HomCoordinates Obj D} {T : HomCoordinates Obj D'} (E : BalancedFamily S T)
    {U V U' V' : Obj} (g : (S.conn U').hom (S.conn U) 0)
    (h : (S.conn V).hom (S.conn V') 0) (x : S.E U V) :
    E.change U' V' (S.composeFixed g h x) =
      T.composeFixed (E.extend U' U g) (E.extend V V' h) (E.change U V x) := by
  apply E.ext
  intro z
  rw [E.eval_change, S.eval_composeFixed, T.eval_composeFixed, E.extend_vector,
    E.eval_change, E.extend_vector]

namespace FormScale.Estimates

variable [IsTopologicalAddGroup A] {b N : ℕ} {F : FormScale D b N}
  (H : F.Estimates) {U V U' V' : F.FreeObject}

/-- A compatible tuple lies in the smooth corner exactly when each level lies in its corner. -/
theorem mem_smooth_corner_iff (P Q : F.Summand) (x : H.smooth.E P.ambient Q.ambient) :
    x ∈ H.smoothSplits.corner P Q ↔
      ∀ n, (H.freeTower P.ambient Q.ambient).tower.eval n x ∈ (H.levelSplits n).corner P Q := by
  let T := (H.freeTower P.ambient Q.ambient).tower
  have eq (n : ℕ) : T.eval n (H.smoothSplits.project P Q x) =
      (H.levelSplits n).project P Q (T.eval n x) := by
    exact (H.change_eq P.ambient Q.ambient n _).symm.trans
      ((H.project_commutes P Q n x).trans
        (congrArg ((H.levelSplits n).project P Q) (H.change_eq P.ambient Q.ambient n x)))
  change H.smoothSplits.project P Q x = x ↔
    ∀ n, (H.levelSplits n).project P Q (T.eval n x) = T.eval n x
  constructor
  · intro hx n
    exact (eq n).symm.trans (congrArg (T.eval n) hx)
  · intro hx
    exact T.ext_limit fun n ↦ (eq n).trans (hx n)

theorem level_fixed_continuous (n : ℕ)
    (g : ((H.completed n).conn U').hom ((H.completed n).conn U) 0)
    (h : ((H.completed n).conn V).hom ((H.completed n).conn V') 0) :
    Continuous ((H.completed n).composeFixed g h) :=
  H.level_continuous n g.val h.val _ ((H.completed n).eval_composeFixed g h)

theorem smooth_fixed_continuous (g : (H.smooth.conn U').hom (H.smooth.conn U) 0)
    (h : (H.smooth.conn V).hom (H.smooth.conn V') 0) :
    Continuous (H.smooth.composeFixed g h) := by
  let W := H.freeTower U V
  let Z := H.freeTower U' V'
  change Continuous (H.smooth.composeFixed g h : W.tower.limit → Z.tower.limit)
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  refine continuous_pi fun n ↦ ?_
  let E := H.extension n
  let C := (H.completed n).composeFixed (E.extend U' U g) (E.extend V V' h)
  have eq (x : W.tower.limit) :
      Z.tower.eval n (H.smooth.composeFixed g h x) = C (W.tower.eval n x) :=
    (H.change_eq U' V' n _).symm.trans
      ((E.change_composeFixed g h x).trans (congrArg C (H.change_eq U V n x)))
  change Continuous fun x : W.tower.limit ↦ Z.tower.eval n (H.smooth.composeFixed g h x)
  simp_rw [eq]
  exact (H.level_fixed_continuous n (E.extend U' U g) (E.extend V V' h)).comp
    (W.tower.eval n).continuous

/-- Smooth Hom has the same topology in any two strict free presentations. -/
theorem smooth_corner_topology {X : Curved.Connection D M} {Y : Curved.Connection D R}
    (s : Curved.ClosedRetract X (H.smooth.conn U)) (t : Curved.ClosedRetract Y (H.smooth.conn V))
    (s' : Curved.ClosedRetract X (H.smooth.conn U'))
    (t' : Curved.ClosedRetract Y (H.smooth.conn V')) (d : ℤ) :
    H.smooth.cornerTopology s t d = H.smooth.cornerTopology s' t' d :=
  le_antisymm
    (H.smooth.cornerTopology_le s t s' t' d (H.smooth_fixed_continuous _ _))
    (H.smooth.cornerTopology_le s' t' s t d (H.smooth_fixed_continuous _ _))

/-- The same independence holds on actual module maps at any fixed Banach level. -/
theorem level_corner_topology (n : ℕ)
    {X : Curved.Connection (H.bounds.level n).coefficients M}
    {Y : Curved.Connection (H.bounds.level n).coefficients R}
    (s : Curved.ClosedRetract X ((H.completed n).conn U))
    (t : Curved.ClosedRetract Y ((H.completed n).conn V))
    (s' : Curved.ClosedRetract X ((H.completed n).conn U'))
    (t' : Curved.ClosedRetract Y ((H.completed n).conn V')) (d : ℤ) :
    (H.completed n).cornerTopology s t d = (H.completed n).cornerTopology s' t' d :=
  le_antisymm
    ((H.completed n).cornerTopology_le s t s' t' d (H.level_fixed_continuous n _ _))
    ((H.completed n).cornerTopology_le s' t' s t d (H.level_fixed_continuous n _ _))

end FormScale.Estimates
end HomDescent
