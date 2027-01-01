module

public import GlobalResolutions.HomologicalMorphisms
public import HolFol.SignedTransport

/-!
# The signed transport of the bracket structure

For an `L∞`-algebroid on a complex with the differential `∂` there are two conventions. Either the
unary bracket on the suspension is `∂`, or it is `-∂`. This file proves the lemma of the paper on
the passage from the first convention to the second one, which is the convention of Section 2.

**The hypotheses.** Let `A` be a commutative algebra over `ℝ`, for example `C^∞(M)`. Let `𝓦` be a
graded module over `A` which is zero in the degrees `n ≥ 0`. Its part of degree `-(d + 1)` is
identified with a module `G d`, and `σ x` is the element of `𝓦` which corresponds to `x` in `G d`.
Symmetric operations `β_n` of degree one on `𝓦` for `n ≥ 1` are the same as one linear map `β` from
the words of `𝓦` to `𝓦`: the operation `β_n` is the restriction of `β` to the words with `n`
letters. Let `ρ` be an `A`-linear map from `G 0` to the derivations of `A`. It is extended by zero
to `𝓦` (`extendedAnchor`). The structure `SymmetricAlgebroidLaw` of the package `HolFol` consists of
the hypotheses of the lemma: the coderivation `B` of `β` has square zero, the anchor annihilates the
values of `β_1` and preserves `β_2`, the operation `β_2` satisfies the Leibniz rule
`β_2(u, f v) = f β_2(u, v) + ρ(u)(f) v`, and the operations `β_n` with `n ≠ 2` are multilinear over
`A`.

**The structures.** The brackets `signedBrackets e neg β` are given by

`σ l_n(x_1, …, x_n) = (-1) ^ (n + ∑ (n - a) d_a) β_n(σ x_1, …, σ x_n)`

for `x_a` of degree `d_a`. Then `l_n` and `ρ` satisfy the laws of Section 2, with the differential
`∂ = β_1 = -l_1`. Let `C` be the automorphism of the words which multiplies the words with `n`
letters by `(-1) ^ n`. The coderivation of the brackets `l_n` is `-C B C⁻¹`.

**The morphisms.** The coalgebras of words contain the empty word. A reduced morphism is one that
preserves the empty word and the counit. It corresponds to a morphism of the coalgebras of nonempty
words, which the paper uses. Let `Φ` be a reduced morphism of dg coalgebras between two such
structures which satisfies the hypotheses of the lemma. They are contained in the structure
`SymmetricMorphismLaw` of `HolFol`. Let `Φ_[r]` be the part of `Φ` on the words with `r` letters
with values in the letters. The maps `signedTaylorMaps e e' neg' Φ` are given by

`σ' F_r(x_1, …, x_r) = (-1) ^ (r + 1 + ∑ (r - a) d_a) Φ_[r](σ x_1, …, σ x_r)`.

They are the Taylor maps of an `∞`-morphism between the transported structures, and the morphism of
coalgebras of this family is `C' Φ C⁻¹`. The transport preserves identities, compositions and unary
maps, and the part `F_r` is zero if and only if `Φ_[r]` is zero. So it preserves strict morphisms,
where all parts with `r ≥ 2` are zero, and reduced morphisms, where the part with `r = 0` is zero.
The `∞`-morphisms with `F_r = 0` for `r ≥ 2` are the same as the strict morphisms in the sense of
Section 2, which are `A`-linear maps. This is the equivalence `strictHomLawEquiv` in the file
`GlobalResolutions/HomologicalStrictMorphisms.lean`.

We also prove the converse. Every family of brackets with an anchor which satisfies the laws of
Section 2 is the transport of exactly one family of symmetric operations with the hypotheses of the
lemma, and the same holds for the morphisms. The package `HolFol` contains the transport for its own
notion of an `L∞`-algebroid, as an equivalence of the category of `L∞`-algebroids with itself
(`HolFol.LInfAlgebroidCat.signedTransportEquivalence`). Here we give the formulas for it in
homological degrees.

The algebra `A` has no differential here. The paper applies the transport before polynomial
parameters with their de Rham differential are adjoined, because the sign change of the whole
differential would also change the sign of the de Rham differential. In general the transport turns
an `L∞`-algebroid over a dg algebra with the differential `d` into an `L∞`-algebroid over the same
algebra with the differential `-d` (`HolFol.LInfAlgebroidCat.signedTransportOverEquivalence`).

## Main definitions

* `signedBrackets e neg β`: the brackets `l_n` of the lemma.
* `signedTaylorMaps e e' neg' Φ`: the Taylor maps `F_r` of the lemma.
* `signedTransportMap e neg e' neg' Φ`: the map `C' Φ C⁻¹` on the words of the modules `G i`.

## Main results

* `suspension_signedBrackets`, `suspension_signedTaylorMaps`: the formulas with the signs.
* `algebroidLaw_signedBrackets`: the brackets `l_n` with the anchor `ρ` are an `L∞`-algebroid in the
  sense of Section 2.
* `suspension_differential_signedBrackets`: the differential `∂` is `β_1`.
* `wordsEquiv_coderivation_signedBrackets`: the coderivation of the brackets is `-C B C⁻¹`.
* `existsUnique_signedBrackets_eq`: the converse for structures.
* `algebroidHomLaw_signedTaylorMaps`: the maps `F_r` are an `∞`-morphism.
* `coalgebraMap_signedTaylorMaps`: its morphism of coalgebras is `C' Φ C⁻¹`.
* `signedTransportMap_id`, `signedTransportMap_comp`, `suspension_signedTaylorMaps_singleton`,
  `signedTaylorMaps_eq_zero_iff`: the transport preserves identities, compositions, unary maps,
  strict morphisms and reduced morphisms.
* `existsUnique_signedTaylorMaps_eq`: the converse for morphisms.
* `homologicalBrackets_signedTransport`, `taylorMaps_signedTransport`: the same formulas for the
  signed transport of the package `HolFol`.
-/

@[expose] public section

open DirectSum HolFol
open GlobalResolutions.Kernel.Balanced
open scoped TensorProduct

noncomputable section

namespace GlobalResolutions.Kernel.CE

/-! ### The transport of the brackets -/

section Brackets

variable {A W : Type*} [CommRing A] [Algebra ℝ A] [AddCommGroup W] [Module ℝ W] [Module A W]
  [IsScalarTower ℝ A W] {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1)))
  (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)

/-- **The brackets of the lemma on the signed transport.** The map `β` contains the symmetric
operations `β_n` on `𝓦`. The value on a list of `n` elements is the value of the bracket `l_n`. See
`suspension_signedBrackets` for the formula on homogeneous elements. -/
def signedBrackets (β : GSym 𝓦.gr →ₗ[ℝ] W) (w : List (⨁ i, G i)) : ⨁ i, G i :=
  (suspensionEquiv e neg).symm (koszul w.length •
    β ((decalageInputs G 0 w).map fun x => GSym.ι 𝓦.gr (suspension e x)).prod)

/-- The signs of the décalage in the product of the letters `σ x_1, …, σ x_n` of homogeneous
elements. -/
theorem prod_decalageInputs (w : List (Σ i, G i)) :
    ((decalageInputs G 0 (slotInputs G w)).map fun x => GSym.ι 𝓦.gr (suspension e x)).prod =
      koszul (decalage (slotDegrees w)) •
        (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod := by
  induction w with
  | nil => simp [slotInputs, slotDegrees, decalage, decalageInputs]
  | cons x w ih =>
    obtain ⟨i, x⟩ := x
    have hl : (w.map fun x => DirectSum.of G x.1 x.2).length = w.length := List.length_map _
    simp only [slotInputs, slotDegrees, List.map_cons, decalageInputs, List.prod_cons, decalage]
      at ih ⊢
    rw [ih, slotSign_of, hl, List.length_map, Nat.add_zero, map_zsmul, map_zsmul, suspension_of,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← koszul_add]

/-- The brackets on arbitrary elements. The signs of the décalage are applied to the inputs. -/
theorem suspension_signedBrackets_apply (β : GSym 𝓦.gr →ₗ[ℝ] W) (w : List (⨁ i, G i)) :
    suspension e (signedBrackets e neg β w) = koszul w.length •
      β ((decalageInputs G 0 w).map fun x => GSym.ι 𝓦.gr (suspension e x)).prod :=
  (suspensionEquiv e neg).apply_symm_apply _

/-- **The formula for the brackets.** For homogeneous elements `x_1, …, x_n` of the degrees
`d_1, …, d_n` this is `σ l_n(x_1, …, x_n) = (-1) ^ (n + ∑ (n - a) d_a) β_n(σ x_1, …, σ x_n)`. -/
theorem suspension_signedBrackets (β : GSym 𝓦.gr →ₗ[ℝ] W) (w : List (Σ i, G i)) :
    suspension e (signedBrackets e neg β (slotInputs G w)) =
      koszul (w.length + decalage (slotDegrees w)) •
        β (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod := by
  rw [suspension_signedBrackets_apply, prod_decalageInputs, map_zsmul, smul_smul, ← koszul_add,
    slotInputs, List.length_map]

/-- The symmetric operations are determined by the brackets. -/
theorem signedBrackets_injective :
    Function.Injective (signedBrackets e neg : (GSym 𝓦.gr →ₗ[ℝ] W) → _) := fun β β' h => by
  refine LinearMap.ext fun c => ?_
  obtain ⟨z, rfl⟩ := (wordsEquiv e neg).surjective c
  refine LinearMap.congr_fun (f := β ∘ₗ (wordsEquiv e neg).toLinearMap)
    (g := β' ∘ₗ (wordsEquiv e neg).toLinearMap) (word_ext ℝ G W fun w => ?_) z
  have h₁ := suspension_signedBrackets e neg β w
  rw [h, suspension_signedBrackets, ← wordsEquiv_wordValue e neg] at h₁
  have h₂ := congrArg (koszul (w.length + decalage (slotDegrees w)) • ·) h₁
  simp only [smul_smul, koszul_sq, one_smul] at h₂
  exact h₂.symm

/-- The brackets of the signed transport of an `L∞`-algebroid of `HolFol` are given by the lemma. -/
theorem homologicalBrackets_signedTransport (s : LInfAlgebroid 𝓦) :
    homologicalBrackets e neg s.signedTransport = signedBrackets e neg s.q := funext fun w =>
  suspension_injective e <| by
    have h := prod_suspension_mem_ar e (decalageInputs G 0 w)
    rw [length_decalageInputs] at h
    rw [suspension_homologicalBrackets_apply, suspension_signedBrackets_apply,
      LInfAlgebroid.toPreLInfAlgebroid_signedTransport,
      s.toPreLInfAlgebroid.signedTransport_q_apply h, negOnePow_smul_eq_koszul_smul]

/-- The formula for the brackets of the signed transport of an `L∞`-algebroid of `HolFol`. -/
theorem suspension_homologicalBrackets_signedTransport (s : LInfAlgebroid 𝓦)
    (w : List (Σ i, G i)) :
    suspension e (homologicalBrackets e neg s.signedTransport (slotInputs G w)) =
      koszul (w.length + decalage (slotDegrees w)) •
        s.q (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod := by
  rw [homologicalBrackets_signedTransport, suspension_signedBrackets]

/-- The signed transport does not change the anchor. -/
theorem partAnchor_signedTransport (s : LInfAlgebroid 𝓦) :
    partAnchor e s.signedTransport = partAnchor e s := LinearMap.ext fun x => by
  rw [partAnchor_apply, partAnchor_apply, LInfAlgebroid.toPreLInfAlgebroid_signedTransport,
    PreLInfAlgebroid.anchor_signedTransport]

section Structure

variable {β : GSym 𝓦.gr →ₗ[ℝ] W} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {l : List (⨁ i, G i) → ⨁ i, G i}

/-- **Signed transport of the bracket structure.** Let the symmetric operations `β_n` of degree one
on `𝓦` define a coderivation with square zero, and let the anchor `ρ` on `G 0`, extended by zero,
annihilate the values of `β_1` and preserve `β_2`. Assume the Leibniz rule for `β_2` and the
multilinearity over `A` of the other operations. Then the brackets
`l_n(x_1, …, x_n) = (-1) ^ (n + ∑ (n - a) d_a) β_n(σ x_1, …, σ x_n)` with the anchor `ρ` are an
`L∞`-algebroid in the sense of Section 2. -/
theorem algebroidLaw_signedBrackets (h : SymmetricAlgebroidLaw β (extendedAnchor e neg ρ)) :
    AlgebroidLaw (signedBrackets e neg β) ρ := by
  have h₁ := algebroidLaw_homologicalBrackets e neg (h.toLInfAlgebroid neg).signedTransport
  rwa [homologicalBrackets_signedTransport, partAnchor_signedTransport,
    partAnchor_symmetricAlgebroidLaw, h.toLInfAlgebroid_q] at h₁

/-- The differential `∂ = -l_1` of the transported structure is `β_1`. -/
theorem suspension_differential_signedBrackets
    (h : SymmetricAlgebroidLaw β (extendedAnchor e neg ρ)) (x : ⨁ i, G i) :
    suspension e ((algebroidLaw_signedBrackets e neg h).differential x) =
      β (GSym.ι 𝓦.gr (suspension e x)) := by
  have h₁ := suspension_signedBrackets_apply e neg β [x]
  rw [(algebroidLaw_signedBrackets e neg h).unary, map_neg, decalageInputs, decalageInputs,
    List.length_nil, List.length_singleton, Nat.add_zero, slotSign_zero, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, Nat.cast_one, ← zero_add (1 : ℤ),
    koszul_add_one, koszul_zero, neg_one_smul] at h₁
  exact neg_injective h₁

/-- The coderivation of the transported brackets is `-C B C⁻¹`. Here `B` is the coderivation of the
operations `β_n`, and `C` multiplies the words with `n` letters by `(-1) ^ n`. So `C⁻¹ = C`. -/
theorem wordsEquiv_coderivation_signedBrackets
    (h : SymmetricAlgebroidLaw β (extendedAnchor e neg ρ)) (z : Split ℝ G) :
    wordsEquiv e neg ((algebroidLaw_signedBrackets e neg h).coderivation z) =
      -GSym.aritySign 𝓦.gr (GSym.coder β (GSym.aritySign 𝓦.gr (wordsEquiv e neg z))) := by
  have key {l : List (⨁ i, G i) → ⨁ i, G i} (hl : BracketLaw G l) {s : LInfAlgebroid 𝓦}
      (hs : homologicalBrackets e neg s = l) :
      hl.coderivation = bracketCoderivation e neg s := by
    subst hs
    exact coderivation_homologicalBrackets e neg s
  have h₁ := LinearMap.congr_fun (key (algebroidLaw_signedBrackets e neg h).toBracketLaw
    (homologicalBrackets_signedTransport e neg (h.toLInfAlgebroid neg))) z
  refine (congrArg (wordsEquiv e neg) h₁).trans ?_
  rw [wordsEquiv_bracketCoderivation]
  exact (h.toLInfAlgebroid neg).toPreLInfAlgebroid.coder_signedTransport _

/-- The brackets of the lemma satisfy the laws of Section 2 if and only if the symmetric operations
satisfy the hypotheses of the lemma. -/
theorem algebroidLaw_signedBrackets_iff :
    AlgebroidLaw (signedBrackets e neg β) ρ ↔
      SymmetricAlgebroidLaw β (extendedAnchor e neg ρ) := by
  refine ⟨fun h => ?_, algebroidLaw_signedBrackets e neg⟩
  have hq : (h.toLInfAlgebroid e neg).signedTransport.q = β := signedBrackets_injective e neg <| by
    rw [← homologicalBrackets_signedTransport, LInfAlgebroid.signedTransport_signedTransport,
      h.homologicalBrackets_toLInfAlgebroid]
  have hρ : (h.toLInfAlgebroid e neg).signedTransport.anchor = extendedAnchor e neg ρ :=
    LinearMap.ext fun y => by
      obtain ⟨x, rfl⟩ := (suspension_bijective e neg).2 y
      rw [anchor_suspension, partAnchor_signedTransport, h.partAnchor_toLInfAlgebroid,
        extendedAnchor_suspension]
  have h₁ := (h.toLInfAlgebroid e neg).signedTransport.symmetricAlgebroidLaw neg
  rwa [hq, hρ] at h₁

/-- **The converse for structures.** Brackets `l_n` with an anchor `ρ` which satisfy the laws of
Section 2 are the signed transport of exactly one family of symmetric operations `β_n` which
satisfies the hypotheses of the lemma. -/
theorem existsUnique_signedBrackets_eq (h : AlgebroidLaw l ρ) :
    ∃! β : GSym 𝓦.gr →ₗ[ℝ] W,
      SymmetricAlgebroidLaw β (extendedAnchor e neg ρ) ∧ signedBrackets e neg β = l := by
  have hl : signedBrackets e neg (h.toLInfAlgebroid e neg).signedTransport.q = l := by
    rw [← homologicalBrackets_signedTransport, LInfAlgebroid.signedTransport_signedTransport,
      h.homologicalBrackets_toLInfAlgebroid]
  refine ⟨(h.toLInfAlgebroid e neg).signedTransport.q,
    ⟨(algebroidLaw_signedBrackets_iff e neg).1 ?_, hl⟩, fun β hβ =>
      signedBrackets_injective e neg (hβ.2.trans hl.symm)⟩
  rwa [hl]

end Structure

end Brackets

/-! ### The transport of the morphisms -/

section Morphisms

variable {A W W' W'' : Type*} [CommRing A] [Algebra ℝ A]
  [AddCommGroup W] [Module ℝ W] [Module A W] [IsScalarTower ℝ A W]
  {𝓦 : GrModule (Cdga.ofComm ℝ A) W}
  [AddCommGroup W'] [Module ℝ W'] [Module A W'] [IsScalarTower ℝ A W']
  {𝓦' : GrModule (Cdga.ofComm ℝ A) W'}
  [AddCommGroup W''] [Module ℝ W''] [Module A W''] [IsScalarTower ℝ A W'']
  {𝓦'' : GrModule (Cdga.ofComm ℝ A) W''}
  {G G' G'' : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)] [∀ i, AddCommGroup (G' i)] [∀ i, Module A (G' i)]
  [∀ i, Module ℝ (G' i)] [∀ i, IsScalarTower ℝ A (G' i)] [∀ i, AddCommGroup (G'' i)]
  [∀ i, Module A (G'' i)] [∀ i, Module ℝ (G'' i)] [∀ i, IsScalarTower ℝ A (G'' i)]
  (e : ∀ i : ℕ, G i ≃ₗ[A] 𝓦.baseGr (-(i + 1))) (neg : ∀ n, 0 ≤ n → 𝓦.gr n = ⊥)
  (e' : ∀ i : ℕ, G' i ≃ₗ[A] 𝓦'.baseGr (-(i + 1))) (neg' : ∀ n, 0 ≤ n → 𝓦'.gr n = ⊥)
  (e'' : ∀ i : ℕ, G'' i ≃ₗ[A] 𝓦''.baseGr (-(i + 1))) (neg'' : ∀ n, 0 ≤ n → 𝓦''.gr n = ⊥)

/-- **The map `C' Φ C⁻¹` of the lemma on the signed transport.** Here `C` and `C'` multiply the
words with `r` letters by `(-1) ^ r`, so that `C⁻¹ = C`. The map is written for the words of the
modules `G i` and `G' i`. -/
def signedTransportMap (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) : Split ℝ G →ₗ[ℝ] Split ℝ G' :=
  wordsConj e neg e' neg'
    ((GSym.aritySign 𝓦'.gr).toLinearMap ∘ₗ Φ ∘ₗ (GSym.aritySign 𝓦.gr).toLinearMap)

/-- Under the isomorphisms of the words this map is `C' Φ C`. -/
theorem wordsEquiv_signedTransportMap (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) (z : Split ℝ G) :
    wordsEquiv e' neg' (signedTransportMap e neg e' neg' Φ z) =
      GSym.aritySign 𝓦'.gr (Φ (GSym.aritySign 𝓦.gr (wordsEquiv e neg z))) :=
  wordsEquiv_wordsConj e neg e' neg' _ z

/-- The signed transport preserves the identity. -/
theorem signedTransportMap_id :
    signedTransportMap e neg e neg (LinearMap.id : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦.gr) = LinearMap.id :=
  LinearMap.ext fun z => (wordsEquiv e neg).injective <| by
    rw [wordsEquiv_signedTransportMap, LinearMap.id_apply, GSym.aritySign_aritySign,
      LinearMap.id_apply]

/-- **The signed transport preserves the composition.** The sign maps in the middle cancel. -/
theorem signedTransportMap_comp (Φ' : GSym 𝓦'.gr →ₗ[ℝ] GSym 𝓦''.gr)
    (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) :
    signedTransportMap e neg e'' neg'' (Φ' ∘ₗ Φ) =
      signedTransportMap e' neg' e'' neg'' Φ' ∘ₗ signedTransportMap e neg e' neg' Φ :=
  LinearMap.ext fun z => (wordsEquiv e'' neg'').injective <| by
    rw [wordsEquiv_signedTransportMap, LinearMap.comp_apply, LinearMap.comp_apply,
      wordsEquiv_signedTransportMap, wordsEquiv_signedTransportMap, GSym.aritySign_aritySign]

/-- **The Taylor maps of the lemma on the signed transport.** The part of `Φ` on the words with `r`
letters and with values in the letters is multiplied by a sign. The value on a list of `r` elements
is the value of the Taylor map `F_r`. See `suspension_signedTaylorMaps` for the formula on
homogeneous elements. -/
def signedTaylorMaps (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) (w : List (⨁ i, G i)) : ⨁ i, G' i :=
  (suspensionEquiv e' neg').symm (koszul (w.length + 1) • GSym.letter 𝓦'.gr
    (Φ ((decalageInputs G 0 w).map fun x => GSym.ι 𝓦.gr (suspension e x)).prod))

omit [IsScalarTower ℝ A W] [∀ i, IsScalarTower ℝ A (G i)] in
/-- The Taylor maps on arbitrary elements. The signs of the décalage are applied to the inputs. -/
theorem suspension_signedTaylorMaps_apply (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr)
    (w : List (⨁ i, G i)) :
    suspension e' (signedTaylorMaps e e' neg' Φ w) = koszul (w.length + 1) • GSym.letter 𝓦'.gr
      (Φ ((decalageInputs G 0 w).map fun x => GSym.ι 𝓦.gr (suspension e x)).prod) :=
  (suspensionEquiv e' neg').apply_symm_apply _

/-- **The formula for the Taylor maps.** For homogeneous elements `x_1, …, x_r` of the degrees
`d_1, …, d_r` this is
`σ' F_r(x_1, …, x_r) = (-1) ^ (r + 1 + ∑ (r - a) d_a) Φ_[r](σ x_1, …, σ x_r)`, where `Φ_[r]` is the
part of `Φ` on the words with `r` letters with values in the letters. -/
theorem suspension_signedTaylorMaps (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) (w : List (Σ i, G i)) :
    suspension e' (signedTaylorMaps e e' neg' Φ (slotInputs G w)) =
      koszul (w.length + 1 + decalage (slotDegrees w)) • GSym.letter 𝓦'.gr
        (Φ (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod) := by
  rw [suspension_signedTaylorMaps_apply, prod_decalageInputs, map_zsmul, map_zsmul, smul_smul,
    ← koszul_add, slotInputs, List.length_map]

/-- The maps `F_r` of the lemma are the Taylor maps of `C' Φ C⁻¹`. -/
theorem taylorMapsOf_signedTransportMap (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) :
    taylorMapsOf (signedTransportMap e neg e' neg' Φ) = signedTaylorMaps e e' neg' Φ :=
  funext fun w => suspension_injective e' <| by
    have h := prod_suspension_mem_ar e (decalageInputs G 0 w)
    rw [length_decalageInputs] at h
    rw [taylorMapsOf, signedTransportMap, suspension_cogeneratorProjection_wordsConj,
      wordsEquiv_mixedWord, suspension_signedTaylorMaps_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      GSym.letter_aritySign, GSym.aritySign_apply h, negOnePow_smul_eq_koszul_smul, map_zsmul,
      map_zsmul, koszul_add_one, neg_smul]

omit [IsScalarTower ℝ A W] [∀ i, IsScalarTower ℝ A (G i)] in
/-- **The signed transport preserves the unary maps.** The unary Taylor map `F_1` is `Φ_[1]`. -/
theorem suspension_signedTaylorMaps_singleton (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) (x : ⨁ i, G i) :
    suspension e' (signedTaylorMaps e e' neg' Φ [x]) =
      GSym.letter 𝓦'.gr (Φ (GSym.ι 𝓦.gr (suspension e x))) := by
  rw [suspension_signedTaylorMaps_apply, decalageInputs, decalageInputs, List.length_nil,
    List.length_singleton, Nat.add_zero, slotSign_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, koszul_add_one, Nat.cast_one, ← zero_add (1 : ℤ),
    koszul_add_one, koszul_zero, neg_neg, one_smul]

include neg in
/-- **The signed transport preserves strict and reduced morphisms.** The Taylor map `F_r` is zero if
and only if the part `Φ_[r]` of `Φ` is zero. A morphism is strict if the parts with `r ≥ 2` are
zero, and for a reduced morphism the part with `r = 0` is zero. -/
theorem signedTaylorMaps_eq_zero_iff (Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr) (r : ℕ) :
    (∀ w : List (⨁ i, G i), w.length = r → signedTaylorMaps e e' neg' Φ w = 0) ↔
      ∀ c ∈ GSym.ar 𝓦.gr r, GSym.letter 𝓦'.gr (Φ c) = 0 := by
  refine ⟨fun h => (forall_mem_ar_iff e neg (GSym.letter 𝓦'.gr ∘ₗ Φ) r).2 fun w hw => ?_,
    fun h w hw => suspension_injective e' ?_⟩
  · have h₁ := suspension_signedTaylorMaps e e' neg' Φ w
    rw [h (slotInputs G w) ((List.length_map _).trans hw), map_zero,
      ← wordsEquiv_wordValue e neg] at h₁
    have h₂ := congrArg (koszul (w.length + 1 + decalage (slotDegrees w)) • ·) h₁
    simp only [smul_smul, koszul_sq, one_smul, smul_zero] at h₂
    exact h₂.symm
  · have h₁ := prod_suspension_mem_ar e (decalageInputs G 0 w)
    rw [length_decalageInputs, hw] at h₁
    rw [suspension_signedTaylorMaps_apply, h _ h₁, smul_zero, map_zero]

/-! ### The transport of the `∞`-morphisms of `HolFol` -/

section General

variable {s : PreLInfAlgebroid 𝓦} {s' : PreLInfAlgebroid 𝓦'}

/-- The coalgebra map of the signed transport of an `∞`-morphism of `HolFol` is `C' Φ C⁻¹`, where
`Φ` is the coalgebra map of the given `∞`-morphism. -/
theorem homologicalMap_signedTransport (F : LInfHom s s') :
    homologicalMap e neg e' neg' F.signedTransport =
      signedTransportMap e neg e' neg' (GSym.expo F.F) :=
  LinearMap.ext fun z => (wordsEquiv e' neg').injective <| by
    rw [wordsEquiv_homologicalMap, wordsEquiv_signedTransportMap, F.expo_signedTransport]

/-- The Taylor maps of the signed transport of an `∞`-morphism of `HolFol` are given by the
lemma. -/
theorem taylorMaps_signedTransport (F : LInfHom s s') :
    taylorMaps e neg e' neg' F.signedTransport = signedTaylorMaps e e' neg' (GSym.expo F.F) := by
  rw [taylorMaps, homologicalMap_signedTransport, taylorMapsOf_signedTransportMap]

/-- The formula for the Taylor maps of the signed transport of an `∞`-morphism of `HolFol`. -/
theorem suspension_taylorMaps_signedTransport (F : LInfHom s s') (w : List (Σ i, G i)) :
    suspension e' (taylorMaps e neg e' neg' F.signedTransport (slotInputs G w)) =
      koszul (w.length + 1 + decalage (slotDegrees w)) •
        F.F (w.map fun x => GSym.ι 𝓦.gr (gradedLetter e x.1 x.2)).prod := by
  rw [taylorMaps_signedTransport, suspension_signedTaylorMaps, GSym.letter_expo F.isHomog_F F.F_one]

end General

/-! ### The lemma for morphisms -/

section Structure

variable {β : GSym 𝓦.gr →ₗ[ℝ] W} {ρ : G 0 →ₗ[A] Derivation ℝ A A}
  {β' : GSym 𝓦'.gr →ₗ[ℝ] W'} {ρ' : G' 0 →ₗ[A] Derivation ℝ A A}
  {h : SymmetricAlgebroidLaw β (extendedAnchor e neg ρ)}
  {h' : SymmetricAlgebroidLaw β' (extendedAnchor e' neg' ρ')}
  {Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr} {F : List (⨁ i, G i) → ⨁ i, G' i}

/-- **Signed transport of the morphisms.** Let `Φ` be a reduced morphism of dg coalgebras of degree
zero between two structures which satisfy the hypotheses of the lemma. Assume that the Taylor maps
of `Φ` are multilinear over `A`, and that the unary one is compatible with the anchors. Then the
maps `F_r(x_1, …, x_r) = (-1) ^ (r + 1 + ∑ (r - a) d_a) Φ_[r](σ x_1, …, σ x_r)` are an `∞`-morphism
between the transported structures. -/
theorem algebroidHomLaw_signedTaylorMaps (hΦ : SymmetricMorphismLaw
      (h.toLInfAlgebroid neg).toPreLInfAlgebroid (h'.toLInfAlgebroid neg').toPreLInfAlgebroid Φ) :
    AlgebroidHomLaw (algebroidLaw_signedBrackets e neg h) (algebroidLaw_signedBrackets e' neg' h')
      (signedTaylorMaps e e' neg' Φ) := by
  have h₁ := algebroidHomLaw_of_eq e neg e' neg' (s := (h.toLInfAlgebroid neg).signedTransport)
    (s' := (h'.toLInfAlgebroid neg').signedTransport)
    (h := algebroidLaw_signedBrackets e neg h) (h' := algebroidLaw_signedBrackets e' neg' h')
    (homologicalBrackets_signedTransport e neg _)
    ((partAnchor_signedTransport e _).trans (partAnchor_symmetricAlgebroidLaw e neg h))
    (homologicalBrackets_signedTransport e' neg' _)
    ((partAnchor_signedTransport e' _).trans (partAnchor_symmetricAlgebroidLaw e' neg' h'))
    (LInfHom.ofSymmetric neg
      ((h'.toLInfAlgebroid neg').strictAnchor_of_neg neg') hΦ).signedTransport
  have h₂ := taylorMaps_signedTransport e neg e' neg' (LInfHom.ofSymmetric neg
      ((h'.toLInfAlgebroid neg').strictAnchor_of_neg neg') hΦ)
  rw [LInfHom.expo_ofSymmetric] at h₂
  rw [← h₂]
  exact h₁

/-- **The morphism of coalgebras of the transported morphism is `C' Φ C⁻¹`.** -/
theorem coalgebraMap_signedTaylorMaps (hΦ : SymmetricMorphismLaw
      (h.toLInfAlgebroid neg).toPreLInfAlgebroid (h'.toLInfAlgebroid neg').toPreLInfAlgebroid Φ) :
    (algebroidHomLaw_signedTaylorMaps e neg e' neg' hΦ).coalgebraMap =
      signedTransportMap e neg e' neg' Φ := by
  have h₁ := homologicalMap_signedTransport e neg e' neg' (LInfHom.ofSymmetric neg
      ((h'.toLInfAlgebroid neg').strictAnchor_of_neg neg') hΦ)
  rw [LInfHom.expo_ofSymmetric] at h₁
  refine ((algebroidHomLaw_signedTaylorMaps e neg e' neg' hΦ).eq_coalgebraMap ?_
    (taylorMapsOf_signedTransportMap e neg e' neg' Φ)).symm
  rw [← h₁]
  exact coalgebraMapLaw_homologicalMap e neg e' neg' _

/-- **The converse for morphisms.** Every `∞`-morphism between the transported structures is the
signed transport of exactly one morphism `Φ` of dg coalgebras which satisfies the hypotheses of the
lemma. -/
theorem existsUnique_signedTaylorMaps_eq
    (hF : AlgebroidHomLaw (algebroidLaw_signedBrackets e neg h)
      (algebroidLaw_signedBrackets e' neg' h') F) :
    ∃! Φ : GSym 𝓦.gr →ₗ[ℝ] GSym 𝓦'.gr, SymmetricMorphismLaw
      (h.toLInfAlgebroid neg).toPreLInfAlgebroid (h'.toLInfAlgebroid neg').toPreLInfAlgebroid Φ ∧
        signedTaylorMaps e e' neg' Φ = F := by
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_taylorMaps_eq e neg e' neg'
    (s := (h.toLInfAlgebroid neg).signedTransport)
    (s' := (h'.toLInfAlgebroid neg').signedTransport)
    (homologicalBrackets_signedTransport e neg _)
    ((partAnchor_signedTransport e _).trans (partAnchor_symmetricAlgebroidLaw e neg h))
    (homologicalBrackets_signedTransport e' neg' _)
    ((partAnchor_signedTransport e' _).trans (partAnchor_symmetricAlgebroidLaw e' neg' h')) hF
  obtain ⟨F₀, rfl⟩ := (LInfHom.signedTransportEquiv (h.toLInfAlgebroid neg).toPreLInfAlgebroid
    (h'.toLInfAlgebroid neg').toPreLInfAlgebroid).surjective Ψ
  refine ⟨GSym.expo F₀.F, ⟨F₀.symmetricMorphismLaw,
    (taylorMaps_signedTransport e neg e' neg' F₀).symm.trans hΨ⟩, fun Φ ⟨hΦ, hΦ'⟩ => ?_⟩
  have ht := (h'.toLInfAlgebroid neg').strictAnchor_of_neg neg'
  have h₁ := taylorMaps_signedTransport e neg e' neg' (LInfHom.ofSymmetric neg ht hΦ)
  rw [LInfHom.expo_ofSymmetric] at h₁
  have h₂ := (LInfHom.signedTransportEquiv _ _).injective
    (taylorMaps_injective e neg e' neg' (h₁.trans (hΦ'.trans hΨ.symm)))
  rw [← h₂, LInfHom.expo_ofSymmetric]

end Structure

end Morphisms

/-! ### The category of `HolFol` -/

section Category

variable {A : Type} [CommRing A] [Algebra ℝ A]
  {G : ℕ → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)] [∀ i, Module ℝ (G i)]
  [∀ i, IsScalarTower ℝ A (G i)]
  {l : List (⨁ i, G i) → ⨁ i, G i} {ρ : G 0 →ₗ[A] Derivation ℝ A A}

/-- Let `E` be the complex of the modules `G i` with the differential `∂ = -l_1`. The object of the
category of `HolFol` for the operations `l_n` has the dg module `E[1]`, with the differential `-∂`.
The unary bracket of its signed transport is `∂`. -/
theorem AlgebroidLaw.signedTransport_toLInfAlgebroidCat_d (h : AlgebroidLaw l ρ) (x : ⨁ i, G i) :
    (LInfAlgebroidCat.signedTransport.obj h.toLInfAlgebroidCat).dg.d x = h.differential x :=
  (congrArg Neg.neg (h.toLInfAlgebroidCat_d x)).trans (neg_neg (h.differential x))

/-- The dg module of the signed transport of the object for the operations `l_n` is the sum of the
modules `G i`, where `G i` has the degree `-(i + 1)`, with the differential `∂`. -/
theorem AlgebroidLaw.signedTransport_toLInfAlgebroidCat_dg (h : AlgebroidLaw l ρ) :
    (LInfAlgebroidCat.signedTransport.obj h.toLInfAlgebroidCat).dg =
      DGModule.ofComplex h.boundary h.boundary_boundary := by
  have key {𝓓 𝓓' : DGModule (Cdga.ofComm ℝ A) (⨁ i, G i)} (h₁ : 𝓓.toGrModule = 𝓓'.toGrModule)
      (h₂ : 𝓓.d = 𝓓'.d) : 𝓓 = 𝓓' := by
    cases 𝓓
    cases 𝓓'
    cases h₁
    cases h₂
    rfl
  exact key rfl (LinearMap.ext fun x => (h.signedTransport_toLInfAlgebroidCat_d x).trans
    (h.complexD_boundary x).symm)

end Category

end GlobalResolutions.Kernel.CE
