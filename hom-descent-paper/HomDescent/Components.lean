module

public import HomDescent.Columns
public import HomDescent.Connection
public import HomDescent.Shifted
public import HomDescent.SignedTensor

/-!
# Free module data for signed connection insertions

The raw connection coefficients in form degree `k` can be taken at index
`ℓ = b + N + n`. Each multiplication projects them to the index `ℓ - q` of
the incoming block before multiplying. The output at the same index in
form degree `q + k` belongs to level `ℓ + k`.
-/

@[expose] public section

noncomputable section
namespace HomDescent

namespace Tower.Coordinates

variable {T : Tower} (G : T.Coordinates)

/-- Write an adjacent transition with an arbitrary presentation of its upper index. -/
def link {m n} (eq : m = n + 1) : G.A m →L[ℂ] G.A n := by
  subst m
  exact G.p n

theorem op_link {m n} (eq : m = n + 1) (h : n ≤ m) (x : T.X m) :
    G.op n (T.down h x) = (G.tensor m).post (G.tensor n) G.B (G.link eq) (G.op m x) := by
  subst m
  exact G.transition n x

end Tower.Coordinates

universe ui us ux ue uc ua ub ud

/-- Factor the range of each operator block into coefficients and the target fiber. -/
structure Factors (B : Blocks.{ui,us,ux}) where
  E : ℕ → B.I → Type ue
  C : B.I → Type uc
  [eGroup : ∀ n i, NormedAddCommGroup (E n i)]
  [eSpace : ∀ n i, NormedSpace ℂ (E n i)]
  [cGroup : ∀ i, NormedAddCommGroup (C i)]
  [cSpace : ∀ i, NormedSpace ℂ (C i)]
  tensor : ∀ n i, Projective.{ue,uc,ux} (E n i) (C i)
  view : ∀ n i, B.Y i n ≃L[ℂ] (tensor n i).X
  p : ∀ n i, E (n + 1) i →L[ℂ] E n i
  natural : ∀ n i y, view n i (B.p i (Nat.le_succ n) y) =
    (tensor (n + 1) i).map (tensor n i) (p n i) (view (n + 1) i y)

attribute [instance] Factors.eGroup Factors.eSpace Factors.cGroup Factors.cSpace

/-- In the shifted system the factorization is the defining one. -/
def Shifted.factors (A : Shifted) : Factors A.blocks where
  E n (i : A.I) := A.E i (A.index i n)
  C := A.C
  eGroup n (i : A.I) := A.eGroup i (A.index i n)
  eSpace n (i : A.I) := A.eSpace i (A.index i n)
  cGroup := A.cGroup
  cSpace := A.cSpace
  tensor n (i : A.I) := A.tensor i (A.index i n)
  view n (i : A.I) := ContinuousLinearEquiv.refl ℂ (A.tensor i (A.index i n)).X
  p n (i : A.I) := A.p i (A.index_mono i (Nat.le_succ n))
  natural _ _ _ := rfl

variable {B : Blocks.{ui,us,ux}} (P : Factors B) (L : B.ModuleLevels)
  (G : Tower.Coordinates.{ua,ub,ud,ux} L.differential.tower) (R : G.Regularizer)

/-- Regrouped coordinates on generator maps, with the original block domain. -/
def blocksOp (n : ℕ) : B.X n ≃L[ℂ] (G.B →L[ℂ] (G.tensor n).X) := G.op n

/-- Coordinate identities for a free presentation, independent of the connection terms.
The fiber projection selects the input degree, and the inclusion selects the target degree. -/
structure GeneratorCoordinates where
  expanded : ∀ n i, Projective.{_,ud,ux} (P.E n i) G.C
  sourceProj : ∀ i, G.B →L[ℂ] B.B i
  targetIncl : ∀ i, P.C i →L[ℂ] G.C
  source_grade : ∀ i d b, b ∈ G.inputDegree d → B.source i ≠ d → sourceProj i b = 0
  target_grade : ∀ i c, targetIncl i c ∈ G.outputDegree (B.target i)
  embed : ∀ n i, P.E n i →L[ℂ] G.A n
  mul : ∀ n, G.A n →L[ℂ] G.A n →L[ℂ] G.A n
  parity : ∀ n, G.A n →L[ℂ] G.A n
  parity_eq : ∀ n i a, parity n (embed n i a) = (-1 : ℂ) ^ B.form i • embed n i a
  out : ∀ n, (G.tensor n).X ≃L[ℂ] L.N n
  gen : ∀ n, G.B →L[ℂ] L.M n
  evaluate : ∀ n d (x : B.grade n d) b,
    out n (blocksOp L G n x.val b) = (L.coord n d x).val (gen n b)
  regroup : ∀ n (x : B.X n) b, blocksOp L G n x b =
    ∑ i, (expanded n i).map (G.tensor n) (embed n i)
      ((P.tensor n i).right (expanded n i) (targetIncl i) (P.view n i (x i (sourceProj i b))))
  filtration : ∀ n q, G.supported (R.F n q) = B.cutoff n q
  form_support : ∀ n (x : B.X n) (q : ℕ),
    (∀ b, blocksOp L G n x b ∈ (G.tensor n).piece (fun a _ ↦ a ∈ G.formDegree n q)) →
      ∀ j, B.form j ≠ q → x j = 0

variable {P L G R} (A : GeneratorCoordinates P L G R)

/-- Form-`k` generator components at a common coefficient index and the two
orders of coefficient multiplication. Every product condition is on vectors
in coefficient spaces. The tensors `W` and `Q` have the source and target
fiber as second factor, respectively. -/
structure Component.{uf} (k : ℕ) where
  F : ℕ → Type uf
  [group : ∀ n, NormedAddCommGroup (F n)]
  [space : ∀ n, NormedSpace ℂ (F n)]
  W : ∀ n, Projective.{uf,ub,ux} (F n) G.B
  Q : ∀ n, Projective.{uf,ud,ux} (F n) G.C
  p : ∀ n, F (n + 1) →L[ℂ] F n
  source : ∀ n, G.B →L[ℂ] (W n).X
  target : ∀ n, G.C →L[ℂ] (Q n).X
  source_grade : ∀ n d b, b ∈ G.inputDegree d →
    source n b ∈ (W n).piece (fun _ x ↦ x ∈ G.inputDegree (d + 1 - k))
  target_grade : ∀ n d c, c ∈ G.outputDegree d →
    target n c ∈ (Q n).piece (fun _ x ↦ x ∈ G.outputDegree (d + 1 - k))
  source_compat : ∀ n b, (W (n + 1)).map (W n) (p n) (source (n + 1) b) = source n b
  target_compat : ∀ n c, (Q (n + 1)).map (Q n) (p n) (target (n + 1) c) = target n c
  left : ∀ n i, P.E n i →L[ℂ] F n →L[ℂ] G.A (n + k)
  right : ∀ n i, F n →L[ℂ] P.E n i →L[ℂ] G.A (n + k)
  left_grade : ∀ n i a w, left n i a w ∈ G.formDegree (n + k) (B.form i + k : ℕ)
  right_grade : ∀ n i w a, right n i w a ∈ G.formDegree (n + k) (B.form i + k : ℕ)
  left_compat : ∀ n i a w,
    G.link (Nat.add_right_comm n 1 k) (left (n + 1) i a w) =
      left n i (P.p n i a) (p n w)
  right_compat : ∀ n i w a,
    G.link (Nat.add_right_comm n 1 k) (right (n + 1) i w a) =
      right n i (p n w) (P.p n i a)
  project : ∀ n, F n →L[ℂ] G.A n
  left_drop : ∀ n i a w, G.drop n k (left n i a w) = A.mul n (A.embed n i a) (project n w)
  right_drop : ∀ n i w a, G.drop n k (right n i w a) = A.mul n (project n w) (A.embed n i a)
  asCoeff : ∀ n, F n →ₗ[ℂ] L.K n
  asCoeff_grade : ∀ n w, asCoeff n w ∈ (L.coeff n).grade k
  realize : ∀ n, (W n).X →L[ℂ] L.M n
  realize_tmul : ∀ n w b, realize n ((W n).tmul w b) = (L.src n).act (asCoeff n w) (A.gen n b)
  act_tmul : ∀ n w a c,
    A.out n ((G.tensor n).tmul (A.mul n (project n w) a) c) =
      (L.tgt n).act (asCoeff n w) (A.out n ((G.tensor n).tmul a c))

attribute [instance] Component.group Component.space

end HomDescent
