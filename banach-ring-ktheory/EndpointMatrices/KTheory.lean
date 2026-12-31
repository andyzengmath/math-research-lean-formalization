module

public import BanachK.KZero
public import EndpointMatrices.Lifting

/-!
# The groups `K₀(R)` and `K₀(Q)`

Let `R` be the product of the rings `C^∞_ext([aᵢ, bᵢ]; ℂ)` of a finite family of `m` intervals with
`aᵢ < bᵢ`, and let `Q` be the product of the rings of formal power series at the endpoints. The
ranks of idempotent matrices give isomorphisms `K₀(R) ≅ ℤᵐ` and `K₀(Q) ≅ ℤ²ᵐ`, and the map
`K₀(R) → K₀(Q)` which is induced by the Taylor map repeats the rank of each interval at its two
endpoints. This is equation (5.1).

Both isomorphisms are cases of `pi_rankHom_bijective`. That theorem concerns a product of finitely
many rings `A j` with ring homomorphisms `A j → ℂ`, and it assumes that an idempotent matrix over
`A j` whose image has rank `k` is equivalent to the identity matrix of size `k`. For smooth
functions and for power series this follows from Lemma 5.1.
-/

@[expose] public section

open Set PowerSeries BanachK

namespace EndpointMatrices

universe u v

section ComplexRank

variable {m n : Type*} [Fintype m] [Fintype n] {p : Matrix m m ℂ} {q : Matrix n n ℂ}

/-- Equivalent idempotent complex matrices have the same rank. -/
theorem rank_eq_of_idemEquiv (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (h : IdemEquiv p q) : p.rank = q.rank := by
  obtain ⟨u, v, huv, hvu⟩ := h
  exact rank_eq_of_mul_eq hp hq huv hvu

/-- The rank of a block sum of idempotent complex matrices is the sum of the ranks. -/
theorem rank_fromBlocks_of_isIdempotentElem (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) :
    (Matrix.fromBlocks p 0 0 q).rank = p.rank + q.rank := by
  rw [← Nat.cast_inj (R := ℂ), Nat.cast_add, rank_eq_trace_of_isIdempotentElem hp,
    rank_eq_trace_of_isIdempotentElem hq,
    rank_eq_trace_of_isIdempotentElem (isIdempotentElem_fromBlocks hp hq), Matrix.trace_fromBlocks]

/-- The rank of an equivalence class of idempotent complex matrices. -/
noncomputable def projClassRank : ProjClass ℂ → ℕ :=
  Quotient.lift (fun p ↦ p.mat.rank) fun p q h ↦ rank_eq_of_idemEquiv p.idem q.idem h

theorem projClassRank_mk (p : Matrix m m ℂ) (hp : IsIdempotentElem p) :
    projClassRank (ProjClass.mk p hp) = p.rank :=
  Matrix.rank_submatrix p _ _

/-- The homomorphism `K₀(ℂ) → ℤ` which sends the class of an idempotent matrix to its rank. -/
noncomputable def complexRankHom : KZero ℂ →+ ℤ :=
  Algebra.GrothendieckAddGroup.lift
    { toFun x := projClassRank x
      map_zero' := by
        rw [ProjClass.zero_def, projClassRank_mk, Matrix.rank_zero, Nat.cast_zero]
      map_add' x y := by
        induction x using ProjClass.ind with | h _ p hp
        induction y using ProjClass.ind with | h _ q hq
        rw [ProjClass.mk_add_mk, projClassRank_mk, projClassRank_mk, projClassRank_mk,
          rank_fromBlocks_of_isIdempotentElem hp hq, Nat.cast_add] }

theorem complexRankHom_cls (p : Matrix m m ℂ) (hp : IsIdempotentElem p) :
    complexRankHom (KZero.cls p hp) = p.rank :=
  (AddSubmonoid.LocalizationMap.lift_eq _ _ _).trans (congrArg _ (projClassRank_mk p hp))

end ComplexRank

variable {ι : Type*} {a b : ι → ℝ}

/-- For a ring homomorphism `f : R → ℂ`, the homomorphism `K₀(R) → ℤ` which sends the class of an
idempotent matrix `p` to the rank of `f(p)`. -/
noncomputable def rankHom {R : Type u} [Ring R] (f : R →+* ℂ) : KZero R →+ ℤ :=
  complexRankHom.comp (KZero.map f)

theorem rankHom_cls {R : Type u} [Ring R] (f : R →+* ℂ) {n : ℕ} (p : Matrix (Fin n) (Fin n) R)
    (hp : IsIdempotentElem p) : rankHom f (KZero.cls p hp) = (p.map f).rank := by
  rw [rankHom, AddMonoidHom.comp_apply, KZero.map_cls, complexRankHom_cls]

theorem rankHom_free {R : Type u} [Ring R] (f : R →+* ℂ) (k : ℕ) :
    rankHom f (KZero.free R k) = k := by
  rw [KZero.free, rankHom_cls, Matrix.map_one f (map_zero f) (map_one f), Matrix.rank_one,
    Fintype.card_fin]

theorem rankHom_map {R : Type u} [Ring R] {S : Type v} [Ring S] (f : R →+* S) (g : S →+* ℂ)
    (c : KZero R) : rankHom g (KZero.map f c) = rankHom (g.comp f) c :=
  congrArg complexRankHom (KZero.map_map g f c)

section Product

/-! A family of ring homomorphisms `π j : S → A j` describes `S` as the product of the rings `A j`
if `RingHom.pi π` is bijective. -/

variable {J S : Type*} {A : J → Type*} [Ring S] [∀ j, Ring (A j)] {π : ∀ j, S →+* A j}
variable {m n : Type*}

/-- Matrices over a product of rings are equal if their components in every factor are equal. -/
theorem matrix_ext_of_injective_pi (hπ : Function.Injective (RingHom.pi π)) {M N : Matrix m n S}
    (h : ∀ j, M.map (π j) = N.map (π j)) : M = N :=
  Matrix.ext fun k l ↦ hπ (funext fun j ↦ congrFun (congrFun (h j) k) l)

/-- Matrices over the factors of a product of rings are the components of one matrix over the
product. -/
theorem exists_matrix_of_surjective_pi (hπ : Function.Surjective (RingHom.pi π))
    (N : ∀ j, Matrix m n (A j)) : ∃ M : Matrix m n S, ∀ j, M.map (π j) = N j := by
  choose M hM using fun k l ↦ hπ fun j ↦ N j k l
  exact ⟨.of M, fun j ↦ Matrix.ext fun k l ↦ congrFun (hM k l) j⟩

/-- Matrices over a product of rings are equivalent if their components in every factor are
equivalent. -/
theorem idemEquiv_of_bijective_pi [Fintype m] [Fintype n]
    (hπ : Function.Bijective (RingHom.pi π)) {p : Matrix m m S} {q : Matrix n n S}
    (h : ∀ j, IdemEquiv (p.map (π j)) (q.map (π j))) : IdemEquiv p q := by
  choose u v huv hvu using h
  obtain ⟨U, hU⟩ := exists_matrix_of_surjective_pi hπ.2 u
  obtain ⟨V, hV⟩ := exists_matrix_of_surjective_pi hπ.2 v
  exact ⟨U, V, matrix_ext_of_injective_pi hπ.1 fun j ↦ by rw [Matrix.map_mul, hU, hV, huv],
    matrix_ext_of_injective_pi hπ.1 fun j ↦ by rw [Matrix.map_mul, hU, hV, hvu]⟩

/-- The product over `ι` of the rings `B × B` is the product of the rings `B` over `ι ⊕ ι`. -/
theorem pi_fst_snd_bijective {ι B : Type*} [Ring B] :
    Function.Bijective (RingHom.pi (Sum.elim
      (fun i : ι ↦ (RingHom.fst B B).comp (Pi.evalRingHom (fun _ ↦ B × B) i))
      fun i : ι ↦ (RingHom.snd B B).comp (Pi.evalRingHom (fun _ ↦ B × B) i))) :=
  ⟨fun _ _ h ↦ funext fun i ↦ Prod.ext (congrFun h (.inl i)) (congrFun h (.inr i)),
    fun z ↦ ⟨fun i ↦ (z (.inl i), z (.inr i)), funext (Sum.rec (fun _ ↦ rfl) fun _ ↦ rfl)⟩⟩

variable {ε : ∀ j, A j →+* ℂ}

/-- The injectivity in `pi_rankHom_bijective`. It holds for infinite products too. -/
theorem pi_rankHom_injective (hπ : Function.Bijective (RingHom.pi π))
    (hε : ∀ (j : J) (n k : ℕ) (p : Matrix (Fin n) (Fin n) (A j)), IsIdempotentElem p →
      (p.map (ε j)).rank = k → IdemEquiv p (1 : Matrix (Fin k) (Fin k) (A j))) :
    Function.Injective (AddMonoidHom.pi fun j ↦ rankHom ((ε j).comp (π j)) : KZero S →+ J → ℤ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub x
  refine sub_eq_zero.2 (KZero.cls_eq_of_equiv _ _ (idemEquiv_of_bijective_pi hπ fun j ↦ ?_))
  rw [Matrix.map_one _ (map_zero (π j)) (map_one (π j))]
  refine hε j n k _ (isIdempotentElem_map _ hp) ?_
  have h : rankHom ((ε j).comp (π j)) (KZero.cls p hp - KZero.free S k) = 0 := congrFun hx j
  rw [map_sub, rankHom_cls, rankHom_free, sub_eq_zero, Nat.cast_inj] at h
  exact h

/-- The surjectivity in `pi_rankHom_bijective`. It needs no assumption on the idempotent matrices
over the factors. -/
theorem pi_rankHom_surjective [Finite J] (hπ : Function.Bijective (RingHom.pi π)) :
    Function.Surjective
      (AddMonoidHom.pi fun j ↦ rankHom ((ε j).comp (π j)) : KZero S →+ J → ℤ) := by
  intro d
  obtain ⟨k, hk⟩ := Finite.exists_le fun j ↦ (d j).natAbs
  obtain ⟨p, hp⟩ := exists_matrix_of_surjective_pi hπ.2 fun j ↦
    diagIdem (A j) (2 * k) (d j + k).toNat
  have hidem : IsIdempotentElem p := matrix_ext_of_injective_pi hπ.1 fun j ↦ by
    rw [Matrix.map_mul, hp]
    exact isIdempotentElem_diagIdem _ _ _
  refine ⟨KZero.cls p hidem - KZero.free S k, funext fun j ↦ ?_⟩
  have hj := hk j
  have hrank : ((p.map (π j)).map (ε j)).rank = (d j + k).toNat := by
    rw [hp, map_diagIdem, rank_diagIdem (by omega)]
  have h : rankHom ((ε j).comp (π j)) (KZero.cls p hidem) = (d j + k).toNat :=
    (rankHom_cls _ p hidem).trans (congrArg _ hrank)
  rw [AddMonoidHom.pi_apply, map_sub, h, rankHom_free]
  omega

/-- Let `S` be the product of finitely many rings `A j`, with the projections `π j`, and let
`ε j : A j → ℂ` be ring homomorphisms. If every idempotent matrix over `A j` whose image has rank
`k` is equivalent to the identity matrix of size `k`, then the ranks give an isomorphism from
`K₀(S)` to the group of functions `J → ℤ`. The index type `J` may be empty; then both groups are
trivial. -/
theorem pi_rankHom_bijective [Finite J] (hπ : Function.Bijective (RingHom.pi π))
    (hε : ∀ (j : J) (n k : ℕ) (p : Matrix (Fin n) (Fin n) (A j)), IsIdempotentElem p →
      (p.map (ε j)).rank = k → IdemEquiv p (1 : Matrix (Fin k) (Fin k) (A j))) :
    Function.Bijective (AddMonoidHom.pi fun j ↦ rankHom ((ε j).comp (π j)) : KZero S →+ J → ℤ) :=
  ⟨pi_rankHom_injective hπ hε, pi_rankHom_surjective hπ⟩

end Product

section NormalForm

/-- An idempotent matrix of extendible smooth functions which has rank `k` at one point is
equivalent to the identity matrix of size `k`. -/
theorem idemEquiv_one_of_rank_eval_eq {a b : ℝ} (x : Icc a b) {n k : ℕ}
    {P : Matrix (Fin n) (Fin n) (smoothExt a b)} (hP : IsIdempotentElem P)
    (hk : (P.map (smoothExt.eval x)).rank = k) :
    IdemEquiv P (1 : Matrix (Fin k) (Fin k) (smoothExt a b)) := by
  obtain ⟨d, hd, hdx, g, hg⟩ := exists_eq_conj_diagIdem (x.2.1.trans x.2.2) hP
  obtain rfl : d = k := (hdx x).symm.trans hk
  exact exists_mul_eq_of_eq_conj_diagIdem hd hg

/-- An idempotent matrix of formal power series whose constant term has rank `k` is equivalent to
the identity matrix of size `k`. -/
theorem idemEquiv_one_of_rank_constantCoeff_eq {n k : ℕ} {P : Matrix (Fin n) (Fin n) ℂ⟦X⟧}
    (hP : IsIdempotentElem P) (hk : (P.map (constantCoeff (R := ℂ))).rank = k) :
    IdemEquiv P (1 : Matrix (Fin k) (Fin k) ℂ⟦X⟧) := by
  obtain ⟨hd, g, hg⟩ := exists_eq_conj_diagIdem_powerSeries hP
  subst hk
  exact exists_mul_eq_of_eq_conj_diagIdem hd hg

end NormalForm

/-- The first isomorphism before (5.1): `K₀(R) ≅ ℤᵐ` by the ranks on the intervals. The rank on the
interval with index `i` can be taken at any point `x i`. -/
theorem kZero_smoothRing_bijective [Finite ι] (x : ∀ i, Icc (a i) (b i)) :
    Function.Bijective
      (AddMonoidHom.pi fun i ↦ rankHom (SmoothRing.eval i (x i)) :
        KZero (SmoothRing a b) →+ ι → ℤ) :=
  pi_rankHom_bijective (π := Pi.evalRingHom fun i ↦ smoothExt (a i) (b i)) Function.bijective_id
    (ε := fun i ↦ smoothExt.eval (x i))
    fun i _ _ _ hp hk ↦ idemEquiv_one_of_rank_eval_eq (x i) hp hk

/-- The second isomorphism before (5.1): `K₀(Q) ≅ ℤ²ᵐ` by the ranks of the constant terms. -/
theorem kZero_endpointRing_bijective [Finite ι] :
    Function.Bijective
      (AddMonoidHom.pi fun i ↦
        (rankHom (EndpointRing.left i)).prod (rankHom (EndpointRing.right i)) :
        KZero (EndpointRing ι) →+ ι → ℤ × ℤ) :=
  ((Equiv.sumArrowEquivProdArrow ι ι ℤ).trans
    (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ ℤ) fun _ ↦ ℤ).symm).bijective.comp
      (pi_rankHom_bijective pi_fst_snd_bijective (ε := fun _ ↦ constantCoeff (R := ℂ))
        fun _ _ _ _ hp hk ↦ idemEquiv_one_of_rank_constantCoeff_eq hp hk)

/-- The rank of a class in `K₀(R)` on an interval does not depend on the point. -/
theorem rankHom_eval_eq (i : ι) (x y : Icc (a i) (b i)) (c : KZero (SmoothRing a b)) :
    rankHom (SmoothRing.eval i x) c = rankHom (SmoothRing.eval i y) c := by
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub c
  obtain ⟨d, -, hd, -⟩ := exists_eq_conj_diagIdem (x.2.1.trans x.2.2)
    (isIdempotentElem_map (Pi.evalRingHom _ i) hp)
  rw [map_sub, map_sub, rankHom_cls, rankHom_cls, rankHom_free, rankHom_free]
  exact congrArg (fun r : ℕ ↦ (r : ℤ) - k) ((hd x).trans (hd y).symm)

/-- Equation (5.1): in terms of ranks, the map `K₀(R) → K₀(Q)` induced by the Taylor map repeats the
rank of each interval at its two endpoints. -/
theorem rankHom_map_endpointTaylor (h : ∀ i, a i < b i) (i : ι) (x : Icc (a i) (b i))
    (c : KZero (SmoothRing a b)) :
    rankHom (EndpointRing.left i) (KZero.map (endpointTaylor h) c) =
        rankHom (SmoothRing.eval i x) c ∧
      rankHom (EndpointRing.right i) (KZero.map (endpointTaylor h) c) =
        rankHom (SmoothRing.eval i x) c := by
  have hl : (EndpointRing.left i).comp (endpointTaylor h) =
      SmoothRing.eval i ⟨a i, left_mem_Icc.2 (h i).le⟩ :=
    RingHom.ext fun f ↦ constantCoeff_taylor (h i) _ (f i)
  have hr : (EndpointRing.right i).comp (endpointTaylor h) =
      SmoothRing.eval i ⟨b i, right_mem_Icc.2 (h i).le⟩ :=
    RingHom.ext fun f ↦ constantCoeff_taylor (h i) _ (f i)
  rw [rankHom_map, rankHom_map, hl, hr]
  exact ⟨rankHom_eval_eq i _ x c, rankHom_eval_eq i _ x c⟩

end EndpointMatrices
