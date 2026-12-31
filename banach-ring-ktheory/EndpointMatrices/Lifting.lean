module

public import EndpointMatrices.Idempotent
public import EndpointMatrices.Invertible
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Prod

/-!
# Lifting matrices from the endpoints of a family of intervals

For a family of intervals `[aᵢ, bᵢ]` this file proves the statements of Theorem 5.2 and of
Propositions 5.3 and 5.4 on the Taylor map `R → Q`, where `R` is the product of the rings
`C^∞_ext([aᵢ, bᵢ]; ℂ)` and `Q` is the product of the rings of formal power series at the endpoints.

The lifts are first constructed for one interval. Matrices over a product of rings are then
assembled from their factors, so the family may be infinite, and the intervals need not be disjoint.
-/

@[expose] public section

open Set PowerSeries
open scoped ContDiff Nat

namespace EndpointMatrices

section Factorization

variable {n l d : ℕ} {R : Type*} [CommRing R]

/-- If the idempotent complex matrices `p` and `q` satisfy `p = v u` and `q = u v`, then their ranks
agree. -/
theorem rank_eq_of_mul_eq {m n : Type*} [Fintype m] [Fintype n] {p : Matrix m m ℂ}
    {q : Matrix n n ℂ} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) {u : Matrix n m ℂ}
    {v : Matrix m n ℂ} (hvu : v * u = p) (huv : u * v = q) : p.rank = q.rank := by
  rw [← Nat.cast_inj (R := ℂ), rank_eq_trace_of_isIdempotentElem hp,
    rank_eq_trace_of_isIdempotentElem hq, ← hvu, ← huv, Matrix.trace_mul_comm]

theorem map_conj_diagIdem {S : Type*} [CommRing S] (f : R →+* S) (g : GL (Fin n) R) (d : ℕ) :
    (g.1 * diagIdem R n d * (g⁻¹).1).map f =
      (Matrix.GeneralLinearGroup.map f g).1 * diagIdem S n d *
        ((Matrix.GeneralLinearGroup.map f g)⁻¹).1 := by
  rw [Matrix.map_mul, Matrix.map_mul, map_diagIdem]
  rfl

/-- Let `P = A B` be idempotent, and let `Q = A' B'` with `B' A' = 1`. If `u = Q u P` and `u v = Q`,
then the product of `B' u A` and `B v A'` is `1`. -/
theorem corner_mul_corner {P : Matrix (Fin n) (Fin n) R} {Q : Matrix (Fin l) (Fin l) R}
    (hP : IsIdempotentElem P) {A : Matrix (Fin n) (Fin d) R} {B : Matrix (Fin d) (Fin n) R}
    {A' : Matrix (Fin l) (Fin d) R} {B' : Matrix (Fin d) (Fin l) R} {u : Matrix (Fin l) (Fin n) R}
    {v : Matrix (Fin n) (Fin l) R} (h₁ : A * B = P) (h₁' : A' * B' = Q) (h₂' : B' * A' = 1)
    (hu : u = Q * u * P) (huv : u * v = Q) : B' * u * A * (B * v * A') = 1 := by
  have huP : u * P = u := by
    rw [hu, Matrix.mul_assoc, hP.eq]
  calc B' * u * A * (B * v * A') = B' * (u * (A * B)) * v * A' := by simp only [Matrix.mul_assoc]
    _ = B' * (u * v) * A' := by rw [h₁, huP, Matrix.mul_assoc B' u v]
    _ = B' * A' * (B' * A') := by rw [huv, ← h₁']; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h₂', Matrix.one_mul]

end Factorization

section OneInterval

variable {a b : ℝ} {n l : ℕ}

/-- The Taylor map of one interval, into the product of the power series rings at the left and at
the right endpoint. -/
noncomputable def taylorPair (h : a < b) : smoothExt a b →+* ℂ⟦X⟧ × ℂ⟦X⟧ :=
  (taylor h ⟨a, left_mem_Icc.2 h.le⟩).prod (taylor h ⟨b, right_mem_Icc.2 h.le⟩)

/-- The Taylor map of one interval is surjective, by Borel's lemma. -/
theorem taylorPair_surjective (h : a < b) : Function.Surjective (taylorPair h) := by
  rintro ⟨p, q⟩
  obtain ⟨f, hf, hfa, hfb⟩ := exists_contDiff_iteratedDeriv_eq_two h.ne
    (fun k ↦ (k ! : ℂ) * coeff k p) (fun k ↦ (k ! : ℂ) * coeff k q)
  have hk (k : ℕ) : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  refine ⟨smoothExt.ofContDiff f hf, Prod.ext (PowerSeries.ext fun k ↦ ?_)
    (PowerSeries.ext fun k ↦ ?_)⟩
  · exact (coeff_taylor_ofContDiff h _ f hf k).trans
      (by rw [hfa, mul_div_cancel_left₀ _ (hk k)])
  · exact (coeff_taylor_ofContDiff h _ f hf k).trans
      (by rw [hfb, mul_div_cancel_left₀ _ (hk k)])

/-- Theorem 5.2 for one interval. -/
theorem generalLinearGroup_map_taylorPair_surjective (h : a < b) (n : ℕ) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin n) (taylorPair h)) := by
  intro U
  obtain ⟨G, hG₁, hG₂⟩ := exists_generalLinearGroup_taylor_eq h
    (Matrix.GeneralLinearGroup.map (RingHom.fst _ _) U)
    (Matrix.GeneralLinearGroup.map (RingHom.snd _ _) U)
  exact ⟨G, (Matrix.GeneralLinearGroup.prodEquiv _ _ _).injective (Prod.ext hG₁ hG₂)⟩

/-- Proposition 5.3 for one interval, the necessary condition. -/
theorem rank_constantCoeff_taylorPair_eq (h : a < b) {P : Matrix (Fin n) (Fin n) (smoothExt a b)}
    (hP : IsIdempotentElem P) :
    ((P.map (taylorPair h)).map ((constantCoeff (R := ℂ)).comp (RingHom.fst _ _))).rank =
      ((P.map (taylorPair h)).map ((constantCoeff (R := ℂ)).comp (RingHom.snd _ _))).rank := by
  obtain ⟨d, -, hd, -⟩ := exists_eq_conj_diagIdem h.le hP
  have key (x : Icc a b) : ((P.map (taylor h x)).map (constantCoeff (R := ℂ))).rank = d := by
    rw [← hd x]
    congr 1
    ext i j
    exact constantCoeff_taylor h x (P i j)
  exact (key ⟨a, _⟩).trans (key ⟨b, _⟩).symm

/-- Proposition 5.3 for one interval, the sufficient condition. -/
theorem exists_isIdempotentElem_taylorPair_eq (h : a < b)
    {p : Matrix (Fin n) (Fin n) (ℂ⟦X⟧ × ℂ⟦X⟧)} (hp : IsIdempotentElem p)
    (hrank : (p.map ((constantCoeff (R := ℂ)).comp (RingHom.fst _ _))).rank =
      (p.map ((constantCoeff (R := ℂ)).comp (RingHom.snd _ _))).rank) :
    ∃ P : Matrix (Fin n) (Fin n) (smoothExt a b), IsIdempotentElem P ∧
      P.map (taylorPair h) = p := by
  obtain ⟨-, U, hU⟩ := exists_eq_conj_diagIdem_powerSeries (hp.map (RingHom.fst _ _).mapMatrix)
  obtain ⟨-, V, hV⟩ := exists_eq_conj_diagIdem_powerSeries (hp.map (RingHom.snd _ _).mapMatrix)
  obtain ⟨G, hG₁, hG₂⟩ := exists_generalLinearGroup_taylor_eq h U V
  set d := (p.map ((constantCoeff (R := ℂ)).comp (RingHom.fst _ _))).rank
  refine ⟨G.1 * diagIdem _ n d * (G⁻¹).1, ?_,
    (Matrix.prodEquiv _ _ _ _).injective (Prod.ext ?_ ?_)⟩
  · have h₁ := isIdempotentElem_diagIdem (smoothExt a b) n d
    simp only [IsIdempotentElem, mul_assoc, Units.inv_mul_cancel_left, h₁.mul_self_mul]
  · refine (map_conj_diagIdem (taylor h ⟨a, left_mem_Icc.2 h.le⟩) G d).trans ?_
    rw [hG₁]
    exact hU.symm
  · refine (map_conj_diagIdem (taylor h ⟨b, right_mem_Icc.2 h.le⟩) G d).trans ?_
    rw [hG₂, hrank]
    exact hV.symm

/-- Proposition 5.4 for one interval. -/
theorem exists_rectangular_taylorPair_eq (h : a < b) {p : Matrix (Fin n) (Fin n) (smoothExt a b)}
    {q : Matrix (Fin l) (Fin l) (smoothExt a b)} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {u' : Matrix (Fin l) (Fin n) (ℂ⟦X⟧ × ℂ⟦X⟧)}
    {v' : Matrix (Fin n) (Fin l) (ℂ⟦X⟧ × ℂ⟦X⟧)}
    (hu : u' = q.map (taylorPair h) * u' * p.map (taylorPair h))
    (hv : v' = p.map (taylorPair h) * v' * q.map (taylorPair h))
    (hvu : v' * u' = p.map (taylorPair h)) (huv : u' * v' = q.map (taylorPair h)) :
    ∃ (u : Matrix (Fin l) (Fin n) (smoothExt a b)) (v : Matrix (Fin n) (Fin l) (smoothExt a b)),
      u = q * u * p ∧ v = p * v * q ∧ v * u = p ∧ u * v = q ∧
        u.map (taylorPair h) = u' ∧ v.map (taylorPair h) = v' := by
  obtain ⟨d, hd, hdp, g, hg⟩ := exists_eq_conj_diagIdem h.le hp
  obtain ⟨d', hd', hdq, g', hg'⟩ := exists_eq_conj_diagIdem h.le hq
  let j := taylorPair h
  have hpj : IsIdempotentElem (p.map j) := hp.map j.mapMatrix
  have hqj : IsIdempotentElem (q.map j) := hq.map j.mapMatrix
  -- the ranks of `p` and `q` agree at the left endpoint, hence everywhere
  obtain rfl : d = d' := by
    let r : ℂ⟦X⟧ × ℂ⟦X⟧ →+* ℂ := (constantCoeff (R := ℂ)).comp (RingHom.fst _ _)
    have hr {m : ℕ} (M : Matrix (Fin m) (Fin m) (smoothExt a b)) :
        (M.map j).map r = M.map (smoothExt.eval ⟨a, left_mem_Icc.2 h.le⟩) := by
      ext i k
      exact constantCoeff_taylor h _ (M i k)
    rw [← hdp ⟨a, left_mem_Icc.2 h.le⟩, ← hdq ⟨a, left_mem_Icc.2 h.le⟩, ← hr p, ← hr q]
    exact rank_eq_of_mul_eq (hpj.map r.mapMatrix) (hqj.map r.mapMatrix) (u := u'.map r)
      (v := v'.map r) (by rw [← Matrix.map_mul, hvu]) (by rw [← Matrix.map_mul, huv])
  obtain ⟨α, β, h₁, h₂⟩ := exists_mul_eq_of_eq_conj_diagIdem hd hg
  obtain ⟨α', β', h₁', h₂'⟩ := exists_mul_eq_of_eq_conj_diagIdem hd' hg'
  have k₁ : α.map j * β.map j = p.map j := by rw [← Matrix.map_mul, h₁]
  have k₁' : α'.map j * β'.map j = q.map j := by rw [← Matrix.map_mul, h₁']
  have k₂ : β.map j * α.map j = 1 := by
    rw [← Matrix.map_mul, h₂, Matrix.map_one j (map_zero j) (map_one j)]
  have k₂' : β'.map j * α'.map j = 1 := by
    rw [← Matrix.map_mul, h₂', Matrix.map_one j (map_zero j) (map_one j)]
  -- the formal arrows are given by an invertible matrix of size `d`, which lifts by Theorem 5.2
  obtain ⟨H, hH⟩ := generalLinearGroup_map_taylorPair_surjective h d
    ⟨β'.map j * u' * α.map j, β.map j * v' * α'.map j,
      corner_mul_corner hpj k₁ k₁' k₂' hu huv, corner_mul_corner hqj k₁' k₁ k₂ hv hvu⟩
  have hH₁ : H.1.map j = β'.map j * u' * α.map j := congrArg Units.val hH
  have hH₂ : (H⁻¹).1.map j = β.map j * v' * α'.map j :=
    congrArg (fun g : GL (Fin d) (ℂ⟦X⟧ × ℂ⟦X⟧) ↦ (g⁻¹).1) hH
  refine ⟨α' * H.1 * β, α * (H⁻¹).1 * β', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc α' * H.1 * β = α' * (β' * α') * H.1 * (β * α) * β := by
          rw [h₂, h₂', Matrix.mul_one, Matrix.mul_one]
      _ = q * (α' * H.1 * β) * p := by rw [← h₁, ← h₁']; simp only [Matrix.mul_assoc]
  · calc α * (H⁻¹).1 * β' = α * (β * α) * (H⁻¹).1 * (β' * α') * β' := by
          rw [h₂, h₂', Matrix.mul_one, Matrix.mul_one]
      _ = p * (α * (H⁻¹).1 * β') * q := by rw [← h₁, ← h₁']; simp only [Matrix.mul_assoc]
  · calc α * (H⁻¹).1 * β' * (α' * H.1 * β) = α * ((H⁻¹).1 * (β' * α') * H.1) * β := by
          simp only [Matrix.mul_assoc]
      _ = p := by rw [h₂', Matrix.mul_one, Units.inv_mul, Matrix.mul_one, h₁]
  · calc α' * H.1 * β * (α * (H⁻¹).1 * β') = α' * (H.1 * (β * α) * (H⁻¹).1) * β' := by
          simp only [Matrix.mul_assoc]
      _ = q := by rw [h₂, Matrix.mul_one, Units.mul_inv, Matrix.mul_one, h₁']
  · calc (α' * H.1 * β).map j = α'.map j * β'.map j * u' * (α.map j * β.map j) := by
          rw [Matrix.map_mul, Matrix.map_mul, hH₁]; simp only [Matrix.mul_assoc]
      _ = u' := by rw [k₁, k₁']; exact hu.symm
  · calc (α * (H⁻¹).1 * β').map j = α.map j * β.map j * v' * (α'.map j * β'.map j) := by
          rw [Matrix.map_mul, Matrix.map_mul, hH₂]; simp only [Matrix.mul_assoc]
      _ = v' := by rw [k₁, k₁']; exact hv.symm

end OneInterval

section Family

variable {ι : Type*} {a b : ι → ℝ}

/-- The ring `R = ∏ᵢ C^∞_ext([aᵢ, bᵢ]; ℂ)` of a family of intervals. -/
abbrev SmoothRing (a b : ι → ℝ) : Type _ := ∀ i, smoothExt (a i) (b i)

/-- If the intervals are finitely many and pairwise disjoint, then every element of `R` is the
restriction of one smooth function on the line. -/
theorem SmoothRing.exists_contDiff_eqOn [Finite ι]
    (hd : Pairwise fun i j ↦ Disjoint (Icc (a i) (b i)) (Icc (a j) (b j))) (f : SmoothRing a b) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ ∀ i, ∀ x : Icc (a i) (b i), g x = (f i).1 x := by
  classical
  have := Fintype.ofFinite ι
  choose g hg hgf using fun i ↦ smoothExt.exists_contDiff_eqOn (f i)
  -- cutoffs which are `1` on one of the intervals and `0` on all others
  choose χ hχ _ hχ₀ hχ₁ using fun i ↦ exists_contDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (s := ⋃ j : {j // j ≠ i}, Icc (a j) (b j)) (isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc)
    isClosed_Icc (disjoint_iUnion_left.2 fun j ↦ hd j.2)
  refine ⟨fun x ↦ ∑ i, χ i x • g i x, ContDiff.sum fun i _ ↦ (hχ i).smul (hg i), fun i x ↦ ?_⟩
  beta_reduce
  rw [Finset.sum_eq_single i, (hχ₁ i x).1 x.2, one_smul, hgf]
  · intro j _ hj
    rw [(hχ₀ j x).1 (mem_iUnion.2 ⟨⟨i, hj.symm⟩, x.2⟩), zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- The ring `Q = ∏ᵢ (ℂ⟦y⁻⟧ × ℂ⟦y⁺⟧)` of formal power series at the endpoints. The first component
belongs to the left endpoint `aᵢ`, the second one to the right endpoint `bᵢ`. -/
abbrev EndpointRing (ι : Type*) : Type _ := ι → ℂ⟦X⟧ × ℂ⟦X⟧

/-- The Taylor map `R → Q`. -/
noncomputable def endpointTaylor (h : ∀ i, a i < b i) : SmoothRing a b →+* EndpointRing ι :=
  RingHom.pi fun i ↦ (taylorPair (h i)).comp (Pi.evalRingHom _ i)

/-- The value at a point of the interval with index `i`. -/
def SmoothRing.eval (i : ι) (x : Icc (a i) (b i)) : SmoothRing a b →+* ℂ :=
  (smoothExt.eval x).comp (Pi.evalRingHom _ i)

/-- The constant term at the left endpoint of the interval with index `i`. -/
noncomputable def EndpointRing.left (i : ι) : EndpointRing ι →+* ℂ :=
  (constantCoeff (R := ℂ)).comp ((RingHom.fst _ _).comp (Pi.evalRingHom _ i))

/-- The constant term at the right endpoint of the interval with index `i`. -/
noncomputable def EndpointRing.right (i : ι) : EndpointRing ι →+* ℂ :=
  (constantCoeff (R := ℂ)).comp ((RingHom.snd _ _).comp (Pi.evalRingHom _ i))

theorem map_endpointTaylor_map_eval (h : ∀ i, a i < b i) {m n : Type*}
    (M : Matrix m n (SmoothRing a b)) (i : ι) :
    (M.map (endpointTaylor h)).map (Pi.evalRingHom _ i) =
      (M.map (Pi.evalRingHom _ i)).map (taylorPair (h i)) := rfl

/-- The Taylor map is surjective. -/
theorem endpointTaylor_surjective (h : ∀ i, a i < b i) :
    Function.Surjective (endpointTaylor h) := by
  intro q
  choose f hf using fun i ↦ taylorPair_surjective (h i) (q i)
  exact ⟨f, funext hf⟩

/-- The first part of **Theorem 5.2**: the Taylor map `GL_n(R) → GL_n(Q)` is surjective. -/
theorem generalLinearGroup_map_endpointTaylor_surjective (h : ∀ i, a i < b i) (n : ℕ) :
    Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin n) (endpointTaylor h)) := by
  intro U
  choose G hG using fun i ↦ generalLinearGroup_map_taylorPair_surjective (h i) n
    (Matrix.GeneralLinearGroup.map (Pi.evalRingHom _ i) U)
  exact ⟨(Matrix.GeneralLinearGroup.piEquiv _).symm G,
    (Matrix.GeneralLinearGroup.piEquiv _).injective (funext hG)⟩

/-- The second part of **Theorem 5.2**: a matrix over `Q` with a prescribed inverse lifts to a
matrix over `R` with an inverse which lifts the prescribed inverse. -/
theorem exists_lift_with_inverse (h : ∀ i, a i < b i) {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) (EndpointRing ι)} (hUV : U * V = 1) (hVU : V * U = 1) :
    ∃ G H : Matrix (Fin n) (Fin n) (SmoothRing a b), G * H = 1 ∧ H * G = 1 ∧
      G.map (endpointTaylor h) = U ∧ H.map (endpointTaylor h) = V := by
  obtain ⟨G, hG⟩ := generalLinearGroup_map_endpointTaylor_surjective h n ⟨U, V, hUV, hVU⟩
  exact ⟨G.1, (G⁻¹).1, G.mul_inv, G.inv_mul, congrArg Units.val hG,
    congrArg (fun g : GL (Fin n) (EndpointRing ι) ↦ (g⁻¹).1) hG⟩

/-- **Proposition 5.3**: an idempotent matrix over `Q` lifts to an idempotent matrix over `R` of the
same size exactly when the ranks of its constant terms at the two endpoints of each interval
agree. -/
theorem exists_isIdempotentElem_lift_iff (h : ∀ i, a i < b i) {n : ℕ}
    {p : Matrix (Fin n) (Fin n) (EndpointRing ι)} (hp : IsIdempotentElem p) :
    (∃ P : Matrix (Fin n) (Fin n) (SmoothRing a b), IsIdempotentElem P ∧
      P.map (endpointTaylor h) = p) ↔
    ∀ i, (p.map (EndpointRing.left i)).rank = (p.map (EndpointRing.right i)).rank := by
  constructor
  · rintro ⟨P, hP, rfl⟩ i
    exact rank_constantCoeff_taylorPair_eq (h i) (hP.map (Pi.evalRingHom _ i).mapMatrix)
  · intro hrank
    choose P hP hPp using fun i ↦ exists_isIdempotentElem_taylorPair_eq (h i)
      (hp.map (Pi.evalRingHom _ i).mapMatrix) (hrank i)
    exact ⟨Matrix.piEquiv.symm P, IsIdempotentElem.map (funext hP) Matrix.piRingEquiv.symm,
      Matrix.piEquiv.injective (funext hPp)⟩

/-- The first part of **Proposition 5.4**. That `p` and `q` have the same rank on every interval is
not assumed, because it follows from the other assumptions. -/
theorem exists_rectangular_lift (h : ∀ i, a i < b i) {n l : ℕ}
    {p : Matrix (Fin n) (Fin n) (SmoothRing a b)} {q : Matrix (Fin l) (Fin l) (SmoothRing a b)}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    {u' : Matrix (Fin l) (Fin n) (EndpointRing ι)} {v' : Matrix (Fin n) (Fin l) (EndpointRing ι)}
    (hu : u' = q.map (endpointTaylor h) * u' * p.map (endpointTaylor h))
    (hv : v' = p.map (endpointTaylor h) * v' * q.map (endpointTaylor h))
    (hvu : v' * u' = p.map (endpointTaylor h)) (huv : u' * v' = q.map (endpointTaylor h)) :
    ∃ (u : Matrix (Fin l) (Fin n) (SmoothRing a b)) (v : Matrix (Fin n) (Fin l) (SmoothRing a b)),
      u = q * u * p ∧ v = p * v * q ∧ v * u = p ∧ u * v = q ∧
        u.map (endpointTaylor h) = u' ∧ v.map (endpointTaylor h) = v' := by
  choose u v h₁ h₂ h₃ h₄ h₅ h₆ using fun i ↦ exists_rectangular_taylorPair_eq (h i)
    (hp.map (Pi.evalRingHom _ i).mapMatrix) (hq.map (Pi.evalRingHom _ i).mapMatrix)
    (u' := u'.map (Pi.evalRingHom _ i)) (v' := v'.map (Pi.evalRingHom _ i))
    (by simp only [RingHom.mapMatrix_apply, ← map_endpointTaylor_map_eval, ← Matrix.map_mul, ← hu])
    (by simp only [RingHom.mapMatrix_apply, ← map_endpointTaylor_map_eval, ← Matrix.map_mul, ← hv])
    (by simp only [RingHom.mapMatrix_apply, ← map_endpointTaylor_map_eval, ← Matrix.map_mul, hvu])
    (by simp only [RingHom.mapMatrix_apply, ← map_endpointTaylor_map_eval, ← Matrix.map_mul, huv])
  have ext_pi {m n : Type} {R : ι → Type} [∀ i, CommRing (R i)] {M N : Matrix m n (∀ i, R i)}
      (h : ∀ i, M.map (Pi.evalRingHom R i) = N.map (Pi.evalRingHom R i)) : M = N :=
    Matrix.piEquiv.injective (funext h)
  refine ⟨Matrix.piEquiv.symm u, Matrix.piEquiv.symm v, ext_pi fun i ↦ ?_, ext_pi fun i ↦ ?_,
    ext_pi fun i ↦ ?_, ext_pi fun i ↦ ?_, ext_pi h₅, ext_pi h₆⟩ <;> simp only [Matrix.map_mul]
  exacts [h₁ i, h₂ i, h₃ i, h₄ i]

/-- The last part of **Proposition 5.4**: isomorphic idempotent matrices over `R` have the same rank
at every point of every interval. -/
theorem rank_eval_eq_of_mul_eq {n l : ℕ} {p : Matrix (Fin n) (Fin n) (SmoothRing a b)}
    {q : Matrix (Fin l) (Fin l) (SmoothRing a b)} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) {u : Matrix (Fin l) (Fin n) (SmoothRing a b)}
    {v : Matrix (Fin n) (Fin l) (SmoothRing a b)} (hvu : v * u = p) (huv : u * v = q) (i : ι)
    (x : Icc (a i) (b i)) :
    (p.map (SmoothRing.eval i x)).rank = (q.map (SmoothRing.eval i x)).rank :=
  rank_eq_of_mul_eq (hp.map (SmoothRing.eval i x).mapMatrix)
    (hq.map (SmoothRing.eval i x).mapMatrix) (u := u.map (SmoothRing.eval i x))
    (v := v.map (SmoothRing.eval i x)) (by rw [← Matrix.map_mul, hvu])
    (by rw [← Matrix.map_mul, huv])

end Family

end EndpointMatrices
