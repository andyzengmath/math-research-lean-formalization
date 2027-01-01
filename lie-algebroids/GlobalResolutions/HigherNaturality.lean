module

public import GlobalResolutions.HigherPrismDegenerate
public import GlobalResolutions.VertexInverse

@[expose] public section

/-!
# Higher coefficient naturality for simplicial cochains

Let `S` be a simplicial set, let `X` be a simplicial set of parameters, and let `R` be a graded
ring of coefficients. A family functor assigns to each bar word of the source a total cochain on
`S ⊗ X`. The letters of a word are homogeneous morphisms of the source, and the first letter is the
morphism which is applied last. The value on the empty word is the structure cochain of the
objects, and the values on words of length `k ≥ 1` are the suspended Taylor components of arity
`k`. The collection `f` of these values has degree one and satisfies the family equation
`d f + f ⋆ f = 0`. All this is contained in the structure `HigherCoherence.Bar.Family`.

All values lie in one common ring. For a source with several objects this is a ring of block
matrices with one block for each object. The value on a word of morphisms which are not composable
is then zero, and the value on the identity of an object is the projector onto its block. The
degrees of `R` are bounded below, so the degrees of the objects need a common bound.

A `q`-simplex `τ` of `X` defines the transformation `T_τ = P_τ ∘ f`, where `P_τ` is the higher
prism operator `Raw.higherPrism`. This file proves the identities of Theorem 9.9 for an arbitrary
family functor of this kind. The identities of Lemma 9.8 for the operators are proved in
`Raw.higherPrisms`. In the paper the family functor is the integration functor on total parameter
simplices of Theorem 9.7. It is not constructed here, and its properties are assumptions. Smooth
cochains, bundles with varying fibers and the pullback along a pointed simplex `H` are not
considered.

* `HigherNaturality.transformation` is `T_τ`, and `HigherNaturality.transformation_val` is its
  formula as a signed sum over the shuffle paths.
* `HigherNaturality.vertexFunctor` is the functor obtained by restriction to a vertex of `X`.
* `HigherNaturality.transformation_parameter` and `HigherNaturality.transformation_base` give the
  compatibility with simplicial maps in both variables.
* `HigherNaturality.coherence` is the coherence equation in all positive parameter dimensions and
  all bar arities. `HigherNaturality.edge_closed` and `HigherNaturality.triangle` are the cases of
  dimension one and two.
* `HigherNaturality.edge_inverse` and `HigherNaturality.edge_inverse_closed` show that the
  transformation of an edge has a closed inverse, if the vertical transport is invertible.
* `HigherNaturality.identity_slots` says that in positive parameter dimension the transformations
  vanish on words with an identity morphism of the source.
* `HigherNaturality.normalized`, `HigherNaturality.degenerate_edge` and
  `HigherNaturality.degenerate` are the normalization statements in the simplicial direction. A
  degenerate edge gives the identity, and a degenerate simplex of higher dimension gives zero.

The coherence equation uses only the family equation. The two-sided inverse of an edge uses only the
degree of `f` and the invertibility of the vertical transport. Its closedness uses in addition the
family equation and the coderivation identity `HigherCoherence.Bar.Coderivation` for the bar
differential of the source. It is not assumed that the square of this differential is zero. The
normalization statements assume the corresponding normalization of the family functor.
-/

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace GlobalResolutions

open HigherCoherence Raw

/-! ## Functors and bar collections -/

namespace HigherCoherence.Bar

variable {L A A' : Type*} [Ring A] [Ring A']

/-- The composite of a functor with a morphism of cochain rings, for example with the restriction
of cochains along a simplicial map. -/
def Family.map {B : Bar L} {C : TwistedPrism.Cochains A} {E : TwistedPrism.Cochains A'}
    (φ : TwistedPrism.Endpoint C E) (F : B.Family C) : B.Family E where
  f w := φ.map (F.f w)
  degree w := φ.map_mem (F.degree w)
  mc w := by
    have h := congrArg φ.map (F.mc w)
    have hp : φ.map (B.pre F.f w) = B.pre (fun w => φ.map (F.f w)) w :=
      B.map_pre φ.map.toAddMonoidHom F.f w
    have hs : φ.map (B.star 1 F.f F.f w) =
        B.star 1 (fun w => φ.map (F.f w)) (fun w => φ.map (F.f w)) w := by
      refine (map_splits φ.map.toAddMonoidHom _).trans (splits_congr fun i j _ => ?_)
      exact (map_zsmul φ.map _ _).trans (congrArg _ (map_mul φ.map _ _))
    rw [map_add, map_zero, hs, diff, map_sub, map_zsmul, hp, φ.map_δ (F.degree w)] at h
    exact h

variable (B : Bar L) (N : Subring A) {u v : List L → A}

/-- The convolution of two collections with values in a subring has values in this subring. -/
theorem star_mem (hu : ∀ w, u w ∈ N) (hv : ∀ w, v w ∈ N) (n : ℤ) (w : List L) :
    B.star n u v w ∈ N :=
  splits_mem (S := N.toAddSubgroup) _ fun _ _ _ =>
    N.toAddSubgroup.zsmul_mem (N.mul_mem (hu _) (hv _)) _

theorem atZero_mem {a : A} (ha : a ∈ N) (w : List L) : atZero a w ∈ N := by
  unfold atZero
  split_ifs
  exacts [ha, N.zero_mem]

/-- The bar inverse of a collection with values in a subring has values in this subring, if this
holds for the inverse of the value on the empty word. -/
theorem barInverse_mem {a : A} (hu : ∀ w, u w ∈ N) (ha : a ∈ N) (w : List L) :
    B.barInverse u a w ∈ N := by
  let x : List L → A := atZero 1 - B.star 0 (atZero a) u
  have hx (w : List L) : x w ∈ N :=
    N.sub_mem (atZero_mem N N.one_mem w) (B.star_mem N (atZero_mem N ha) hu 0 w)
  have hp (k : ℕ) : ∀ w, B.power x k w ∈ N := by
    induction k with
    | zero => exact atZero_mem N N.one_mem
    | succ k ih => exact B.star_mem N ih hx 0
  refine B.star_mem N (fun w => ?_) (atZero_mem N ha) 0 w
  simp only [geometric, partialSum, Finset.sum_apply]
  exact N.sum_mem fun k _ => hp k w

end HigherCoherence.Bar

namespace HigherNaturality

variable {L : Type*} {B : Bar L} {S X : SSet.{u}} {R : Type*} [Ring R] [Coeff R] {q : ℕ}

/-! ## The transformations -/

/-- The transformation of a `q`-simplex `τ` of parameters. Its value on a bar word is the higher
prism operator of `τ` applied to the value of the family functor. -/
def transformation (F : B.Family (algebra (S ⊗ X) R)) (τ : X _⦋q⦌) (w : List L) : Cochain S R :=
  higherPrism S R τ (F.f w)

variable (F : B.Family (algebra (S ⊗ X) R))

/-- The transformation as a signed sum over the shuffle paths. -/
theorem transformation_val (τ : X _⦋q⦌) (w : List L) (p : ℕ) (σ : S _⦋p⦌) :
    (transformation F τ w).val p σ = ∑ γ : ShufflePath q p,
      (-1 : ℤ) ^ γ.inv • (F.f w).val (p + q) (S.map γ.base.op σ, X.map γ.param.op τ) := rfl

/-- The transformations are those of `HigherCoherence.Prisms.T` for the shuffle operators. -/
theorem transformation_eq (τ : X _⦋q⦌) :
    transformation F τ = (higherPrisms S X R).T F τ := rfl

/-- The transformation of a `q`-simplex has degree `1 - q` as a collection on suspended words. -/
theorem homogeneous (τ : X _⦋q⦌) :
    B.Homogeneous (algebra S R) (1 - q) (transformation F τ) :=
  (higherPrisms S X R).degree F τ

/-- The Taylor component of arity `k` of the transformation of a `q`-simplex has degree
`1 - q - k`. -/
theorem component_degree (τ : X _⦋q⦌) (w : List L) :
    transformation F τ w ∈ grade S R (1 - q - w.length + (w.map B.degree).sum) :=
  (higherPrisms S X R).component_degree F τ w

/-- The restriction of a family functor to a vertex `v` of the parameters. It is a functor with
values in the total cochains on `S`. -/
def vertexFunctor (v : X _⦋0⦌) : B.Family (algebra S R) :=
  (higherPrisms S X R).vertexFamily F v

/-- In parameter dimension zero the transformation is the functor at the vertex. -/
theorem vertexFunctor_eq (v : X _⦋0⦌) : (vertexFunctor F v).f = transformation F v := rfl

/-- The values of the functor at a vertex are the restrictions of the values of the family
functor. -/
theorem vertexFunctor_apply (v : X _⦋0⦌) (w : List L) :
    (vertexFunctor F v).f w = pullback R (atVertex S v) (F.f w) :=
  higherPrism_vertex v (F.f w)

/-- Change of parameters. The transformation of `τ` for the family functor restricted along a map
`g` of parameters is the transformation of `g τ` for the given family functor. In particular the
transformations are compatible with the faces and degeneracies of a standard simplex of
parameters. -/
theorem transformation_parameter {X' : SSet.{u}} (g : X' ⟶ X) (τ : X' _⦋q⦌) :
    transformation (F.map (endpoint R (S ◁ g))) τ = transformation F (g.app _ τ) :=
  funext fun w => higherPrism_pullback_parameter g τ (F.f w)

/-- Change of base. The transformations for the family functor restricted along a map `g` of base
simplicial sets are the restrictions of the given transformations. -/
theorem transformation_base {S' : SSet.{u}} (g : S' ⟶ S) (τ : X _⦋q⦌) (w : List L) :
    transformation (F.map (endpoint R (g ▷ X))) τ w = pullback R g (transformation F τ w) :=
  higherPrism_pullback_base g τ (F.f w)

/-! ## Coherence -/

/-- **Higher coefficient naturality.** Let `τ` be a parameter simplex of dimension `q + 1`. The
first term is the twisted differential of `T_τ` for the functors at the first and at the last
vertex of `τ`. The second term is the sum of `(-1)^(a(b-1)) T_{τ[0,…,a]} ⋆ T_{τ[a,…,q+1]}` over
`a + b = q + 1` with `a, b ≥ 1`. The third term is the sum of `(-1)^(i+q+1) T_{d_i τ}` over the
inner faces `0 < i < q + 1`. The only assumption is the family equation, which is part of the
structure `Bar.Family`. -/
theorem coherence (τ : X _⦋q + 1⦌) (w : List L) :
    B.D (algebra S R) (vertexFunctor F (first τ)).f (vertexFunctor F (last τ)).f
        (1 - (q + 1 : ℕ)) (transformation F τ) w +
      innerCuts q (fun a b h => koszul (a * ((b : ℤ) - 1)) •
        B.star (1 - b) (transformation F (front τ h)) (transformation F (back τ h)) w) +
      ∑ i : Fin q, koszul ((i.val : ℤ) + 1 + (q + 1 : ℕ)) •
        transformation F (X.δ i.castSucc.succ τ) w = 0 :=
  (higherPrisms S X R).coherence F τ w

/-- The transformation of an edge is closed. It is a natural transformation of degree zero from
the functor at the last vertex to the functor at the first vertex. The only assumption is the
family equation. -/
theorem edge_closed (τ : X _⦋1⦌) :
    B.D (algebra S R) (vertexFunctor F (first τ)).f (vertexFunctor F (last τ)).f 0
      (transformation F τ) = 0 :=
  (higherPrisms S X R).edge_closed F τ

private theorem slice_first_edge (τ : X _⦋2⦌) : Prism.slice 0 1 (by omega) τ = X.δ 2 τ := by
  refine congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => X.map f.op τ) ?_
  ext k
  fin_cases k <;> rfl

private theorem slice_last_edge (τ : X _⦋2⦌) : Prism.slice 1 1 (by omega) τ = X.δ 0 τ := by
  refine congrArg (fun f : ⦋1⦌ ⟶ ⦋2⦌ => X.map f.op τ) ?_
  ext k
  fin_cases k <;> rfl

/-- The triangle identity. The transformation of a triangle `τ` is a homotopy between the
transformation of its long edge and the composite of the transformations of its two short edges.
The only assumption is the family equation. -/
theorem triangle (τ : X _⦋2⦌) (w : List L) :
    B.D (algebra S R) (vertexFunctor F (first τ)).f (vertexFunctor F (last τ)).f (-1)
        (transformation F τ) w =
      transformation F (X.δ 1 τ) w -
        B.star 0 (transformation F (X.δ 2 τ)) (transformation F (X.δ 0 τ)) w := by
  rw [← slice_first_edge, ← slice_last_edge]
  exact (higherPrisms S X R).triangle F τ w

/-! ## The inverse of an edge -/

/-- At a vertex `a` of `S` the transformation of an edge `τ` has the value of the family functor on
the edge `τ` over `a`. On the empty word this is the vertical transport of the objects. -/
theorem transformation_edge_val_zero (τ : X _⦋1⦌) (w : List L) (a : S _⦋0⦌) :
    (transformation F τ w).val 0 a = (F.f w).val 1 (S.σ 0 a, τ) :=
  higherPrism_edge_val_zero τ (F.f w) a

/-- If the vertical transport over each vertex of `S` is the identity, then the transformation of
the edge is the identity in simplicial degree zero. In Theorem 9.9 the assumption holds after the
pullback along a pointed simplex `H`. -/
theorem transformation_edge_vertex (τ : X _⦋1⦌)
    (h : ∀ a : S _⦋0⦌, (F.f []).val 1 (S.σ 0 a, τ) = 1) (a : S _⦋0⦌) :
    (transformation F τ []).val 0 a = 1 :=
  (transformation_edge_val_zero F τ [] a).trans (h a)

/-- The inverse of the transformation of an edge. The function `t` gives the inverses of the
vertical transport. The value on the empty word is a finite geometric series in the simplicial
direction. The other values are given by the geometric series in the bar direction, which is
finite on each word. -/
noncomputable def edgeInverse (τ : X _⦋1⦌) (t : S _⦋0⦌ → R) : List L → Cochain S R :=
  B.barInverse (transformation F τ) (vertexInverse (transformation F τ []) t)

section EdgeInverse

variable (τ : X _⦋1⦌) {t : S _⦋0⦌ → R}

private theorem inverse_nil (ht : ∀ a, t a ∈ Coeff.grade 0)
    (left : ∀ a, t a * (F.f []).val 1 (S.σ 0 a, τ) = 1)
    (right : ∀ a : S _⦋0⦌, (F.f []).val 1 (S.σ 0 a, τ) * t a = 1) :
    TwistedPrism.Inverse (algebra S R) (transformation F τ [])
      (vertexInverse (transformation F τ []) t) := by
  have hu : transformation F τ [] ∈ (algebra S R).grade 0 := by
    simpa [Bar.wordDegree] using homogeneous F τ []
  refine vertexInverse_inverse hu ht (fun a => ?_) fun a => ?_
  · rw [transformation_edge_val_zero, left]
  · rw [transformation_edge_val_zero, right]

/-- **Edges are invertible.** If the vertical transport over each vertex of `S` has an inverse of
internal degree zero, then the transformation of the edge has a two-sided inverse of degree zero
for the bar convolution. Besides the invertibility of the vertical transport this uses only the
degree of the family functor. If the vertical transport is the identity, then one can take the
constant function one for `t`. -/
theorem edge_inverse (ht : ∀ a, t a ∈ Coeff.grade 0)
    (left : ∀ a, t a * (F.f []).val 1 (S.σ 0 a, τ) = 1)
    (right : ∀ a : S _⦋0⦌, (F.f []).val 1 (S.σ 0 a, τ) * t a = 1) :
    B.Homogeneous (algebra S R) 0 (edgeInverse F τ t) ∧
      B.star 0 (edgeInverse F τ t) (transformation F τ) = Bar.atZero 1 ∧
      B.star 0 (transformation F τ) (edgeInverse F τ t) = Bar.atZero 1 :=
  (higherPrisms S X R).edge_inverse F τ (inverse_nil F τ ht left right)

/-- The inverse of the transformation of an edge is closed. It is a natural transformation from the
functor at the first vertex to the functor at the last vertex. Besides the family equation and the
invertibility of the vertical transport this uses the coderivation identity for the bar
differential of the source. -/
theorem edge_inverse_closed (hB : B.Coderivation (Cochain S R))
    (ht : ∀ a, t a ∈ Coeff.grade 0)
    (left : ∀ a, t a * (F.f []).val 1 (S.σ 0 a, τ) = 1)
    (right : ∀ a : S _⦋0⦌, (F.f []).val 1 (S.σ 0 a, τ) * t a = 1) :
    B.D (algebra S R) (vertexFunctor F (last τ)).f (vertexFunctor F (first τ)).f 0
      (edgeInverse F τ t) = 0 :=
  (higherPrisms S X R).edge_inverse_closed F τ hB (inverse_nil F τ ht left right)

end EdgeInverse

/-! ## Identity morphisms of the source -/

section IdentitySlots

variable (isUnit : L → Prop)

/-- In positive parameter dimension the transformations vanish on all words with an identity
morphism of the source. The predicate `isUnit` singles out the letters which are identity
morphisms. The assumptions hold for a strictly unital family functor. Its value on the identity of
an object is the identity of the coefficients of this object, which is a cochain concentrated in
simplicial degree zero. This is the unit cochain if there is only one object, and the projector
onto the block of the object in general. The value on a longer word is zero if one of the letters
is an identity. -/
theorem identity_slots (τ : X _⦋q + 1⦌)
    (unary : ∀ x, isUnit x → ∀ n, (F.f [x]).val (n + 1) = 0)
    (higher : ∀ w, 2 ≤ w.length → (∃ x ∈ w, isUnit x) → F.f w = 0) :
    Bar.Normalized isUnit (transformation F τ) := by
  intro w hw
  match w with
  | [] => simp at hw
  | [x] =>
    ext p σ
    refine (transformation_val F τ [x] p σ).trans (Fintype.sum_eq_zero _ fun γ => ?_)
    have h := congrFun (unary x (by simpa using hw) (p + q)) (S.map γ.base.op σ, X.map γ.param.op τ)
    exact (congrArg _ h).trans (smul_zero _)
  | _ :: _ :: _ => rw [transformation, higher _ (by simp) hw, map_zero]

/-- The functor at a vertex of the parameters is strictly unital if the family functor is strictly
unital. Here `e x` is the value of the identity morphism `x` at the vertices. It is one if there is
only one object, and the projector onto the block of the object in general. -/
theorem vertexFunctor_identity_slots (v : X _⦋0⦌) (e : L → R)
    (unary : ∀ x, isUnit x → F.f [x] = vertexCochain fun _ => e x)
    (higher : ∀ w, 2 ≤ w.length → (∃ x ∈ w, isUnit x) → F.f w = 0) :
    (∀ x, isUnit x → (vertexFunctor F v).f [x] = vertexCochain fun _ => e x) ∧
      ∀ w, 2 ≤ w.length → (∃ x ∈ w, isUnit x) → (vertexFunctor F v).f w = 0 := by
  refine ⟨fun x hx => ?_, fun w hw hx => ?_⟩
  · rw [vertexFunctor_apply, unary x hx]
    ext n σ
    cases n <;> rfl
  · rw [vertexFunctor_apply, higher w hw hx, map_zero]

/-- The inverse of the transformation of an edge vanishes on all words with an identity morphism
of the source. The assumptions are the same as in `HigherNaturality.identity_slots`. -/
theorem edgeInverse_identity_slots (τ : X _⦋1⦌) (t : S _⦋0⦌ → R)
    (unary : ∀ x, isUnit x → ∀ n, (F.f [x]).val (n + 1) = 0)
    (higher : ∀ w, 2 ≤ w.length → (∃ x ∈ w, isUnit x) → F.f w = 0) :
    Bar.Normalized isUnit (edgeInverse F τ t) :=
  B.inverse_normalized (identity_slots F isUnit τ unary higher) _

end IdentitySlots

/-! ## Degenerate simplices -/

section Degenerate

/-- The values of the functor at a vertex are normalized where this holds for the family
functor. -/
theorem vertexFunctor_normalized (v : X _⦋0⦌) {w : List L} (hw : (F.f w).Normalized) :
    ((vertexFunctor F v).f w).Normalized :=
  higherPrism_normalized v hw

/-- The structure cochains of the functor at a vertex are strictly unital if this holds for the
family functor. -/
theorem vertexFunctor_strictUnit (v : X _⦋0⦌) (h₀ : (F.f []).StrictUnit) :
    ((vertexFunctor F v).f []).StrictUnit :=
  higherPrism_vertex_strictUnit v h₀

/-- Both endpoints of the degenerate edge over a vertex are this vertex. -/
theorem endpoints_degenerate_edge (v : X _⦋0⦌) :
    first (X.σ 0 v) = v ∧ last (X.σ 0 v) = v :=
  ⟨(Prism.slice_before_degeneracy 0 (by simp) v).trans (slice_full v),
    (Prism.slice_after_degeneracy 0 (by simp) (by omega) v).trans (slice_full v)⟩

variable (h₀ : (F.f []).StrictUnit) (h : ∀ w, w ≠ [] → (F.f w).Normalized)

include h₀ h

/-- In positive parameter dimension all values of a transformation vanish on the degenerate
simplices of `S`. This assumes that the structure cochains of the family functor are strictly
unital and that its values on words of positive length are normalized. -/
theorem normalized (τ : X _⦋q + 1⦌) (w : List L) : (transformation F τ w).Normalized := by
  refine higherPrism_normalized_of_higher τ ?_
  cases w with
  | nil => exact h₀.2
  | cons x w => exact fun n => h _ (List.cons_ne_nil x w) (n + 1)

/-- The transformation of a degenerate edge is the identity of the functor at its vertex. The
assumptions are the same as in `HigherNaturality.normalized`. -/
theorem degenerate_edge (v : X _⦋0⦌) : transformation F (X.σ 0 v) = Bar.atZero 1 := by
  funext w
  cases w with
  | nil => exact higherPrism_degenerate_edge v h₀
  | cons x w =>
    exact higherPrism_degenerate (X.σ_mem_degenerate 0 v) (h _ (List.cons_ne_nil x w))

/-- The transformation of a degenerate parameter simplex of dimension at least two is zero. The
assumptions are the same as in `HigherNaturality.normalized`. -/
theorem degenerate (hq : 2 ≤ q) {τ : X _⦋q⦌} (hτ : τ ∈ X.degenerate q) :
    transformation F τ = 0 := by
  funext w
  refine higherPrism_degenerate_of_higher hq hτ ?_
  cases w with
  | nil => exact h₀.2
  | cons x w => exact fun n => h _ (List.cons_ne_nil x w) (n + 1)

/-- The inverse of the transformation of an edge has normalized values. The assumptions are the
same as in `HigherNaturality.normalized`. -/
theorem edgeInverse_normalized (τ : X _⦋1⦌) (t : S _⦋0⦌ → R) (w : List L) :
    (edgeInverse F τ t w).Normalized :=
  B.barInverse_mem (Raw.normalized S R) (normalized F h₀ h τ)
    (vertexInverse_normalized (normalized F h₀ h τ []) t) w

end Degenerate

end HigherNaturality

end GlobalResolutions
