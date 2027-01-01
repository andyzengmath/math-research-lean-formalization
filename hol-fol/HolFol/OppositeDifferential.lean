module

public import HolFol.StrictMorphisms

/-!
# The signed transport over a dg algebra

Let `𝓐` be a graded-commutative dg algebra with the differential `d`, and let `𝓐'` be the same
graded algebra with the differential `-d` (`HolFol.Cdga.IsOpposite`). This file describes a
correspondence between the `L∞`-algebroids over `𝓐` and the `L∞`-algebroids over `𝓐'` which changes
the sign of the unary bracket. If `d` is zero, then one can take `𝓐' = 𝓐`. The case of a commutative
algebra without grading and without differential is treated in the file `HolFol.SignedTransport`.

For the morphisms the base ring `k` contains the rational numbers, and for the category `k` is a
field of characteristic zero.

**Structures.** Let `s` be an `L∞`-algebroid over `𝓐` on the graded module `𝓦`, with the brackets
`q` and the Chevalley–Eilenberg differential `Q` of the functions. On the words with `n` letters the
transported structure `s.signedTransportOver h` has the brackets `(-1) ^ n q` and the differential
`(-1) ^ (n + 1) Q` (`HolFol.PreLInfAlgebroid.signedTransportOver_q_apply`,
`HolFol.PreLInfAlgebroid.signedTransportOver_Q_apply`). The part of `Q` with `n = 0` is the
differential of the algebra, which gets the opposite sign. The part with `n = 1` is the anchor,
which is not changed.

Let `C` be the automorphism of the coalgebra `GSym 𝓦.gr` which multiplies the words with `n` letters
by `(-1) ^ n` (`HolFol.GSym.aritySign`), and let `B` be the coderivation of `q`. Then the
coderivation of the new brackets is `-C B C⁻¹`
(`HolFol.PreLInfAlgebroid.coder_signedTransportOver`): the values of `B` with one letter are
multiplied by `-1` by `C`, and so the part of `-C B C⁻¹` with values in the letters is `(-1) ^ n q`
on the words with `n` letters. In particular its square is zero.

**Morphisms.** Let `F` be an `L∞`-morphism, and let `Φ` be its coalgebra map. The morphism
`F.signedTransportOver h` between the transported structures has the Taylor coefficients
`(-1) ^ (n + 1) F` on the words with `n` letters
(`HolFol.LInfHom.signedTransportOver_F_apply`), and its coalgebra map is `C Φ C⁻¹`
(`HolFol.LInfHom.expo_signedTransportOver`).

**Results.**

* The transport from `𝓐` to `𝓐'` and the transport from `𝓐'` to `𝓐` are inverse to each other on the
  structures and on the `L∞`-morphisms
  (`HolFol.LInfAlgebroid.signedTransportOver_signedTransportOver`,
  `HolFol.LInfHom.signedTransportOverEquiv`). The transport preserves the identities, the
  compositions and the first Taylor coefficients
  (`HolFol.LInfHom.signedTransportOver_id`, `HolFol.LInfHom.signedTransportOver_comp`,
  `HolFol.LInfHom.linearPart_signedTransportOver`).
* So the category of `L∞`-algebroids over `𝓐` is equivalent to the category of `L∞`-algebroids over
  `𝓐'` (`HolFol.LInfAlgebroidCat.signedTransportOverEquivalence`), and both compositions of the two
  functors are equal to the identity
  (`HolFol.LInfAlgebroidCat.signedTransportOver_comp_signedTransportOver`). An `L∞`-morphism is
  strict if and only if its transport is strict
  (`HolFol.LInfAlgebroidCat.isStrict_signedTransportOver_iff`).

For example, let an `L∞`-algebroid over a commutative algebra `A` be extended to the dg algebra of
the polynomial forms with values in `A`. The transport of the extended structure is a structure over
the forms with the opposite de Rham differential. If the result has to be a structure over the
forms with the de Rham differential, then the transport has to be done before the extension.
-/

@[expose] public section

universe u

namespace HolFol

open CategoryTheory DirectSum GSym TensorProduct

/-! ### The sign automorphism of the graded-symmetric algebra -/

namespace GSym

variable {k W M : Type*} [CommRing k] [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M]
  {𝒲 : ℤ → Submodule k W} {ℳ : ℤ → Submodule k M}

variable (𝒲) in
/-- The automorphism `C` of the graded-symmetric algebra which multiplies the words with `n` letters
by `(-1) ^ n` (`HolFol.GSym.aritySign_apply`). It is induced by the map `x ↦ -x` of the letters, and
so it is also compatible with the coproduct. -/
noncomputable def aritySign : GSym 𝒲 →ₐ[k] GSym 𝒲 :=
  GSym.map (-LinearMap.id) fun _ _ hx ↦ neg_mem hx

/-- The automorphism `C` maps a letter `x` to `-x`. -/
theorem aritySign_ι (x : W) : aritySign 𝒲 (ι 𝒲 x) = -ι 𝒲 x :=
  (map_ι _ _ x).trans (map_neg (ι 𝒲) x)

/-- The automorphism `C` on a word with the first letter `x`. -/
theorem aritySign_ι_mul (x : W) (c : GSym 𝒲) :
    aritySign 𝒲 (ι 𝒲 x * c) = -(ι 𝒲 x * aritySign 𝒲 c) := by
  rw [map_mul, aritySign_ι, neg_mul]

/-- The automorphism `C` has degree zero. -/
theorem isHomog_aritySign : IsHomog (gr 𝒲) (gr 𝒲) 0 (aritySign 𝒲).toLinearMap := fun i c hc ↦ by
  rw [add_zero]
  exact map_mem_wt _ _ _ hc

/-- The automorphism `C` multiplies the words with `n` letters by `(-1) ^ n`. -/
theorem aritySign_apply {n : ℕ} {c : GSym 𝒲} (hc : c ∈ ar 𝒲 n) :
    aritySign 𝒲 c = (n : ℤ).negOnePow • c := by
  induction hc using Submodule.span_induction with
  | zero => rw [map_zero, smul_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb, smul_add]
  | smul r a _ ha => rw [map_smul, ha, smul_comm]
  | mem c h =>
    obtain ⟨l, hl, hn⟩ := h
    obtain rfl : l.length = n := by simpa using hn
    clear hn
    induction hl with
    | one => rw [map_one, List.length_nil, Nat.cast_zero, Int.negOnePow_zero, one_smul]
    | @cons i x hx l c hc ih =>
      rw [aritySign_ι_mul, ih, List.length_cons, Nat.cast_succ, Int.negOnePow_succ, mul_smul_comm,
        Units.neg_smul]

variable [Decomposition 𝒲] [Decomposition ℳ]

/-- The automorphism `C` is an involution. -/
@[simp]
theorem aritySign_aritySign (c : GSym 𝒲) : aritySign 𝒲 (aritySign 𝒲 c) = c :=
  (map_map _ _ c).trans (map_id_apply _ (fun x ↦ neg_neg x) c)

/-- The automorphism `C` commutes with the signs of the degrees. -/
theorem aritySign_sg (m : ℤ) (c : GSym 𝒲) :
    aritySign 𝒲 (sg (gr 𝒲) m c) = sg (gr 𝒲) m (aritySign 𝒲 c) := map_sg _ _ m c

/-- The automorphism `C` changes the sign of the part with one letter. -/
@[simp]
theorem letter_aritySign (c : GSym 𝒲) : letter 𝒲 (aritySign 𝒲 c) = -letter 𝒲 c := letter_map _ c

/-- The coderivation of `c ↦ (-1) ^ n q c`, where `n` is the number of letters of `c`, is
`-C b C⁻¹` for the coderivation `b` of `q`. -/
theorem coder_comp_aritySign (q : GSym 𝒲 →ₗ[k] W) (c : GSym 𝒲) :
    coder (q ∘ₗ (aritySign 𝒲).toLinearMap) c = -aritySign 𝒲 (coder q (aritySign 𝒲 c)) := by
  have hq (c : GSym 𝒲) : (-LinearMap.id : W →ₗ[k] W) (q c) =
      (-(q ∘ₗ (aritySign 𝒲).toLinearMap)) (aritySign 𝒲 c) := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      aritySign_aritySign, LinearMap.id_apply]
  have h : aritySign 𝒲 (coder q (aritySign 𝒲 c)) =
      coder (-(q ∘ₗ (aritySign 𝒲).toLinearMap)) (aritySign 𝒲 (aritySign 𝒲 c)) :=
    map_coder (-LinearMap.id) (fun _ _ hx ↦ neg_mem hx) hq (aritySign 𝒲 c)
  rw [h, aritySign_aritySign, coder_neg, LinearMap.neg_apply, neg_neg]

omit [Decomposition ℳ] in
/-- The coalgebra map of `c ↦ (-1) ^ (n + 1) F c`, where `n` is the number of letters of `c`, is
`C Φ C⁻¹` for the coalgebra map `Φ` of `F`. -/
theorem expo_neg_comp_aritySign [Algebra ℚ k] {F : GSym 𝒲 →ₗ[k] M} (hF : IsHomog (gr 𝒲) ℳ 0 F)
    (hF1 : F 1 = 0) (c : GSym 𝒲) :
    expo (ℳ := ℳ) (-(F ∘ₗ (aritySign 𝒲).toLinearMap)) c =
      aritySign ℳ (expo F (aritySign 𝒲 c)) := by
  have h₁ : aritySign ℳ (expo F (aritySign 𝒲 c)) =
      expo (ℳ := ℳ) ((-LinearMap.id : M →ₗ[k] M) ∘ₗ F) (aritySign 𝒲 c) :=
    map_expo hF hF1 (-LinearMap.id) (fun _ _ hx ↦ neg_mem hx) (aritySign 𝒲 c)
  have h₂ : expo (ℳ := ℳ) ((-LinearMap.id : M →ₗ[k] M) ∘ₗ F) (aritySign 𝒲 c) =
      expo (ℳ := ℳ) (((-LinearMap.id : M →ₗ[k] M) ∘ₗ F) ∘ₗ (aritySign 𝒲).toLinearMap) c :=
    expo_map (p := -LinearMap.id) (fun _ _ hx ↦ neg_mem hx) _ c
  exact (h₁.trans h₂).symm

end GSym

/-! ### Opposite differentials -/

section Opposite

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

/-- **Opposite differentials.** The dg algebras `𝓐` and `𝓐'` have the same homogeneous parts, and
the differential of `𝓐'` is the negative of the differential of `𝓐`. -/
structure Cdga.IsOpposite (𝓐 𝓐' : Cdga k A) : Prop where
  /-- The homogeneous parts are the same. -/
  gr_eq : 𝓐'.gr = 𝓐.gr
  /-- The differentials have opposite signs. -/
  d_eq : ∀ a, 𝓐'.d a = -𝓐.d a

/-- The dg algebra with the same homogeneous parts and with the differential `-d`. -/
noncomputable def Cdga.negD (𝓐 : Cdga k A) : Cdga k A where
  gr := 𝓐.gr
  d := -𝓐.d
  comm := 𝓐.comm
  d_mem ha := neg_mem (𝓐.d_mem ha)
  d_mul {i a} ha b := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, LinearMap.neg_apply, 𝓐.d_mul ha, neg_add, neg_mul,
      mul_neg, smul_neg]
  d_d a := by rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, 𝓐.d_d, neg_zero, neg_zero]

/-- Every dg algebra has an opposite one. -/
theorem Cdga.isOpposite_negD (𝓐 : Cdga k A) : 𝓐.IsOpposite 𝓐.negD := ⟨rfl, fun _ ↦ rfl⟩

variable {𝓐 𝓐' : Cdga k A}

/-- The relation is symmetric. -/
theorem Cdga.IsOpposite.symm (h : 𝓐.IsOpposite 𝓐') : 𝓐'.IsOpposite 𝓐 :=
  ⟨h.gr_eq.symm, fun a ↦ by rw [h.d_eq, neg_neg]⟩

/-- The homogeneous elements are the same. -/
theorem Cdga.IsOpposite.mem_iff (h : 𝓐.IsOpposite 𝓐') {i : ℤ} {a : A} :
    a ∈ 𝓐'.gr i ↔ a ∈ 𝓐.gr i := by
  rw [h.gr_eq]

variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]

/-- A graded module over `𝓐` is also a graded module over the dg algebra with the opposite
differential. -/
abbrev GrModule.over (h : 𝓐.IsOpposite 𝓐') (𝓦 : GrModule 𝓐 W) : GrModule 𝓐' W where
  gr := 𝓦.gr
  smul_mem ha hx := 𝓦.smul_mem (h.mem_iff.1 ha) hx

/-- A dg module over `𝓐` with the opposite differential is a dg module over the dg algebra with the
opposite differential. -/
@[simps toGrModule d]
noncomputable def DGModule.over (h : 𝓐.IsOpposite 𝓐') (𝓦 : DGModule 𝓐 W) : DGModule 𝓐' W where
  toGrModule := 𝓦.toGrModule.over h
  d := -𝓦.d
  d_mem hx := neg_mem (𝓦.d_mem hx)
  d_smul {i a} ha x := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, 𝓦.d_smul (h.mem_iff.1 ha), h.d_eq, neg_add,
      neg_smul, smul_neg, smul_neg]
  d_d x := by rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, 𝓦.d_d, neg_zero, neg_zero]

end Opposite

/-! ### The transport of the brackets -/

section Brackets

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝓐 𝓐' : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule 𝓐 W}

namespace PreLInfAlgebroid

/-- The signed transport of the brackets and the anchors. On words with `n` letters the brackets are
multiplied by `(-1) ^ n`, and the Chevalley–Eilenberg differential of the functions is multiplied by
`(-1) ^ (n + 1)`. So the differential of the algebra, which is the part with `n = 0`, gets the
opposite sign, and the anchor, which is the part with `n = 1`, is not changed. -/
noncomputable def signedTransportOver (h : 𝓐.IsOpposite 𝓐') (s : PreLInfAlgebroid 𝓦) :
    PreLInfAlgebroid (𝓦.over h) where
  q := s.q ∘ₗ (aritySign 𝓦.gr).toLinearMap
  Q := -s.Q.compl₂ (aritySign 𝓦.gr).toLinearMap
  isHomog_q := by
    have h₁ := s.isHomog_q.comp (isHomog_aritySign (𝒲 := 𝓦.gr))
    rwa [zero_add] at h₁
  q_one := by rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, s.q_one]
  isHomog_Q {i a} ha := by
    have h₁ := (s.isHomog_Q (h.mem_iff.1 ha)).comp (isHomog_aritySign (𝒲 := 𝓦.gr))
    rw [zero_add, ← h.gr_eq] at h₁
    exact h₁.neg
  Q_one a := by
    change -s.Q a (aritySign 𝓦.gr 1) = 𝓐'.d a
    rw [map_one, s.Q_one, h.d_eq]
  Q_mul {i j a b} ha hb c := by
    change -s.Q (a * b) (aritySign 𝓦.gr c) = _ • (b * -s.Q a (aritySign 𝓦.gr c)) +
      _ • (a * -s.Q b (aritySign 𝓦.gr c))
    rw [s.Q_mul (h.mem_iff.1 ha) (h.mem_iff.1 hb), mul_neg, mul_neg, smul_neg, smul_neg, neg_add]
  isLin_Q {j b} hb i a ha x c := by
    change -s.Q b (aritySign 𝓦.gr (ι 𝓦.gr (a • x) * c)) =
      _ • a • -s.Q b (aritySign 𝓦.gr (ι 𝓦.gr x * c))
    rw [aritySign_ι_mul, aritySign_ι_mul, map_neg, map_neg, neg_neg, neg_neg,
      s.isLin_Q (h.mem_iff.1 hb) (h.mem_iff.1 ha)]
  leibniz {i j a x} ha hx c := by
    change s.q (aritySign 𝓦.gr (ι 𝓦.gr (a • x) * c)) =
      _ • a • s.q (aritySign 𝓦.gr (ι 𝓦.gr x * c)) +
        -s.Q a (aritySign 𝓦.gr (sg (GSym.gr 𝓦.gr) j c)) • x
    rw [aritySign_ι_mul, aritySign_ι_mul, map_neg, map_neg, s.leibniz (h.mem_iff.1 ha) hx,
      aritySign_sg, smul_neg, smul_neg, neg_add, neg_smul]
  Q_Q {i a} ha c := by
    have h₀ := s.Q_Q (h.mem_iff.1 ha) (aritySign 𝓦.gr c)
    have h₁ : ins ((-s.Q.compl₂ (aritySign 𝓦.gr).toLinearMap) a)
        (-s.Q.compl₂ (aritySign 𝓦.gr).toLinearMap) c = ins (s.Q a) s.Q (aritySign 𝓦.gr c) :=
      ins_map (p := -LinearMap.id) (fun _ _ hx ↦ neg_mem hx) (-LinearMap.id) LinearMap.id
        (fun c ↦ neg_neg (s.Q a (aritySign 𝓦.gr c)))
        (fun x c ↦ (LinearMap.map_neg₂ s.Q x (aritySign 𝓦.gr c)).symm) c
    have h₂ : (-s.Q.compl₂ (aritySign 𝓦.gr).toLinearMap) a
        (coder (s.q ∘ₗ (aritySign 𝓦.gr).toLinearMap) c) =
          s.Q a (coder s.q (aritySign 𝓦.gr c)) := by
      change -s.Q a (aritySign 𝓦.gr (coder (s.q ∘ₗ (aritySign 𝓦.gr).toLinearMap) c)) = _
      rw [coder_comp_aritySign, map_neg, map_neg, neg_neg, aritySign_aritySign]
    rw [h₁, h₂, h₀]

variable (h : 𝓐.IsOpposite 𝓐') (s : PreLInfAlgebroid 𝓦)

/-- The brackets of the transported structure are `q ∘ C`. -/
theorem signedTransportOver_q (c : GSym 𝓦.gr) :
    (s.signedTransportOver h).q c = s.q (aritySign 𝓦.gr c) := rfl

/-- The differential of the functions for the transported structure is `a ↦ -Q a ∘ C`. -/
theorem signedTransportOver_Q (a : A) (c : GSym 𝓦.gr) :
    (s.signedTransportOver h).Q a c = -s.Q a (aritySign 𝓦.gr c) := rfl

/-- The `n`-ary bracket of the transported structure is the product of `(-1) ^ n` and the given
bracket. -/
theorem signedTransportOver_q_apply {n : ℕ} {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr n) :
    (s.signedTransportOver h).q c = (n : ℤ).negOnePow • s.q c := by
  rw [signedTransportOver_q, aritySign_apply hc, map_units_smul]

/-- The values of the differential of the functions on the words with `n` letters are multiplied by
`(-1) ^ (n + 1)`. For `n = 0` this is the differential of the algebra, and for `n = 1` it is the
anchor. -/
theorem signedTransportOver_Q_apply (a : A) {n : ℕ} {c : GSym 𝓦.gr} (hc : c ∈ ar 𝓦.gr n) :
    (s.signedTransportOver h).Q a c = (n + 1 : ℤ).negOnePow • s.Q a c := by
  rw [signedTransportOver_Q, aritySign_apply hc, map_units_smul, Int.negOnePow_succ, Units.neg_smul]

/-- The unary bracket of the transported structure has the opposite sign. -/
theorem signedTransportOver_q_ι (x : W) :
    (s.signedTransportOver h).q (ι 𝓦.gr x) = -s.q (ι 𝓦.gr x) := by
  rw [signedTransportOver_q, aritySign_ι, map_neg]

/-- The binary bracket is not changed. -/
theorem signedTransportOver_q_ι_mul_ι (x y : W) :
    (s.signedTransportOver h).q (ι 𝓦.gr x * ι 𝓦.gr y) = s.q (ι 𝓦.gr x * ι 𝓦.gr y) := by
  rw [signedTransportOver_q, map_mul, aritySign_ι, aritySign_ι, neg_mul_neg]

/-- The anchor is not changed. -/
theorem signedTransportOver_Q_ι (a : A) (x : W) :
    (s.signedTransportOver h).Q a (ι 𝓦.gr x) = s.Q a (ι 𝓦.gr x) := by
  rw [signedTransportOver_Q, aritySign_ι, map_neg, neg_neg]

variable {s} in
/-- If there are no higher anchors, then the transported structure has no higher anchors. -/
theorem StrictAnchor.signedTransportOver (hs : s.StrictAnchor) :
    (s.signedTransportOver h).StrictAnchor := fun a x y c ↦ by
  change -s.Q a (aritySign 𝓦.gr (ι 𝓦.gr x * (ι 𝓦.gr y * c))) = 0
  rw [aritySign_ι_mul, aritySign_ι_mul, mul_neg, neg_neg, hs a x y, neg_zero]

/-- The coderivation of the transported structure is `-C b C⁻¹`, where `b` is the coderivation of
the given structure. -/
theorem coder_signedTransportOver (c : GSym 𝓦.gr) :
    coder (s.signedTransportOver h).q c = -aritySign 𝓦.gr (coder s.q (aritySign 𝓦.gr c)) :=
  coder_comp_aritySign s.q c

/-- The signed transports in the two directions are inverse to each other. -/
theorem signedTransportOver_signedTransportOver :
    (s.signedTransportOver h).signedTransportOver h.symm = s := by
  obtain ⟨q, Q⟩ := s
  have hq : (q ∘ₗ (aritySign 𝓦.gr).toLinearMap) ∘ₗ (aritySign 𝓦.gr).toLinearMap = q :=
    LinearMap.ext fun c ↦ congrArg q (aritySign_aritySign c)
  have hQ : -(-Q.compl₂ (aritySign 𝓦.gr).toLinearMap).compl₂ (aritySign 𝓦.gr).toLinearMap = Q :=
    LinearMap.ext₂ fun a c ↦ (neg_neg _).trans (congrArg (Q a) (aritySign_aritySign c))
  unfold signedTransportOver
  simp only [hq, hQ]

end PreLInfAlgebroid

namespace LInfAlgebroid

/-- **The signed transport of an `L∞`-algebroid over a dg algebra.** The brackets with `n` inputs
are multiplied by `(-1) ^ n`, and the anchor is not changed. If there are higher anchors, then the
one with `n` inputs is multiplied by `(-1) ^ (n + 1)`. The result is an `L∞`-algebroid over the dg
algebra with the opposite differential. The coderivation of the new brackets is `-C B C⁻¹`, where
`B` is the coderivation of the given brackets and `C` multiplies the words with `n` letters by
`(-1) ^ n`. So its square is zero, which gives the Jacobi identities. -/
noncomputable def signedTransportOver (h : 𝓐.IsOpposite 𝓐') (s : LInfAlgebroid 𝓦) :
    LInfAlgebroid (𝓦.over h) where
  toPreLInfAlgebroid := s.toPreLInfAlgebroid.signedTransportOver h
  jacobi c := by
    rw [s.toPreLInfAlgebroid.coder_signedTransportOver, map_neg,
      PreLInfAlgebroid.signedTransportOver_q, aritySign_aritySign, s.jacobi, neg_zero]

/-- The underlying structure without the Jacobi identities is the signed transport of the given
one. -/
theorem toPreLInfAlgebroid_signedTransportOver (h : 𝓐.IsOpposite 𝓐') (s : LInfAlgebroid 𝓦) :
    (s.signedTransportOver h).toPreLInfAlgebroid = s.toPreLInfAlgebroid.signedTransportOver h := rfl

/-- The signed transports of `L∞`-algebroids in the two directions are inverse to each other. -/
theorem signedTransportOver_signedTransportOver (h : 𝓐.IsOpposite 𝓐') (s : LInfAlgebroid 𝓦) :
    (s.signedTransportOver h).signedTransportOver h.symm = s :=
  LInfAlgebroid.eq_of_q_of_Q
    (congrArg PreLInfAlgebroid.q (s.toPreLInfAlgebroid.signedTransportOver_signedTransportOver h))
    (congrArg PreLInfAlgebroid.Q (s.toPreLInfAlgebroid.signedTransportOver_signedTransportOver h))

end LInfAlgebroid

end Brackets

/-! ### The transport of the morphisms -/

section Morphisms

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A] {𝓐 𝓐' : Cdga k A}
variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W]
variable {M : Type*} [AddCommGroup M] [Module k M] [Module A M]
variable {P : Type*} [AddCommGroup P] [Module k P] [Module A P]
variable {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {𝓟 : GrModule 𝓐 P}
variable {s : PreLInfAlgebroid 𝓦} {t : PreLInfAlgebroid 𝓜} {r : PreLInfAlgebroid 𝓟}

namespace LInfHom

/-- **The signed transport of an `L∞`-morphism.** The Taylor coefficient with `n` inputs is
multiplied by `(-1) ^ (n + 1)`. The coalgebra map of the new morphism is `C Φ C⁻¹`, where `Φ` is the
coalgebra map of the given morphism. So it commutes with the coderivations `-C B C⁻¹` of the
transported structures. -/
noncomputable def signedTransportOver (h : 𝓐.IsOpposite 𝓐') (F : LInfHom s t) :
    LInfHom (s.signedTransportOver h) (t.signedTransportOver h) where
  F := -(F.F ∘ₗ (aritySign 𝓦.gr).toLinearMap)
  F_one := by
    rw [LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one, F.F_one,
      neg_zero]
  isHomog_F := by
    have h₁ := F.isHomog_F.comp (isHomog_aritySign (𝒲 := 𝓦.gr))
    rw [zero_add] at h₁
    exact h₁.neg
  isLin_F i a ha x c := by
    change -F.F (aritySign 𝓦.gr (ι 𝓦.gr (a • x) * c)) =
      _ • a • -F.F (aritySign 𝓦.gr (ι 𝓦.gr x * c))
    rw [aritySign_ι_mul, aritySign_ι_mul, map_neg, map_neg, neg_neg, neg_neg,
      F.isLin_F (h.mem_iff.1 ha)]
  map_q c := by
    rw [expo_neg_comp_aritySign F.isHomog_F F.F_one, PreLInfAlgebroid.signedTransportOver_q,
      aritySign_aritySign, F.map_q, PreLInfAlgebroid.coder_signedTransportOver, map_neg,
      LinearMap.neg_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, aritySign_aritySign,
      neg_neg]
  map_Q a c := by
    rw [expo_neg_comp_aritySign F.isHomog_F F.F_one, PreLInfAlgebroid.signedTransportOver_Q,
      PreLInfAlgebroid.signedTransportOver_Q, aritySign_aritySign, F.map_Q]

variable (h : 𝓐.IsOpposite 𝓐')

/-- The Taylor coefficients of the transported morphism are `-F ∘ C`. -/
theorem signedTransportOver_F (F : LInfHom s t) (c : GSym 𝓦.gr) :
    (F.signedTransportOver h).F c = -F.F (aritySign 𝓦.gr c) := rfl

/-- The `n`-ary Taylor coefficient of the transported morphism is the product of `(-1) ^ (n + 1)`
and the given Taylor coefficient. -/
theorem signedTransportOver_F_apply (F : LInfHom s t) {n : ℕ} {c : GSym 𝓦.gr}
    (hc : c ∈ ar 𝓦.gr n) : (F.signedTransportOver h).F c = (n + 1 : ℤ).negOnePow • F.F c := by
  rw [signedTransportOver_F, aritySign_apply hc, map_units_smul, Int.negOnePow_succ, Units.neg_smul]

/-- The coalgebra map of the transported morphism is `C Φ C⁻¹`, where `Φ` is the coalgebra map of
the given morphism. -/
theorem expo_signedTransportOver (F : LInfHom s t) (c : GSym 𝓦.gr) :
    expo (F.signedTransportOver h).F c = aritySign 𝓜.gr (expo F.F (aritySign 𝓦.gr c)) :=
  expo_neg_comp_aritySign F.isHomog_F F.F_one c

/-- The first Taylor coefficient is not changed. -/
theorem linearPart_signedTransportOver (F : LInfHom s t) :
    (F.signedTransportOver h).linearPart = F.linearPart :=
  LinearMap.ext fun x ↦ by
    rw [linearPart_apply, linearPart_apply, signedTransportOver_F, aritySign_ι, map_neg, neg_neg]

/-- The signed transport is compatible with the composition. -/
theorem signedTransportOver_comp [IsScalarTower k A P] (G : LInfHom t r) (F : LInfHom s t) :
    (G.comp F).signedTransportOver h = (G.signedTransportOver h).comp (F.signedTransportOver h) :=
  LInfHom.ext <| LinearMap.ext fun c ↦ by
    rw [comp_F, expo_signedTransportOver, signedTransportOver_F, signedTransportOver_F,
      aritySign_aritySign, comp_F]

/-- The signed transport preserves the identities. -/
theorem signedTransportOver_id [IsScalarTower k A W] (s : PreLInfAlgebroid 𝓦) :
    (LInfHom.id s).signedTransportOver h = LInfHom.id (s.signedTransportOver h) :=
  LInfHom.ext <| LinearMap.ext fun c ↦ by
    rw [signedTransportOver_F, id_F, id_F, letter_aritySign, neg_neg]

/-- The signed transports of `L∞`-morphisms in the two directions are inverse to each other. -/
theorem signedTransportOver_signedTransportOver_F (F : LInfHom s t) :
    ((F.signedTransportOver h).signedTransportOver h.symm).F = F.F :=
  LinearMap.ext fun c ↦ by
    rw [signedTransportOver_F, signedTransportOver_F, aritySign_aritySign, neg_neg]

variable (s t) in
/-- **The signed transport is a bijection** from the `L∞`-morphisms `s → t` to the `L∞`-morphisms
of the transported structures. Its inverse is the signed transport in the other direction. -/
noncomputable def signedTransportOverEquiv :
    LInfHom s t ≃ LInfHom (s.signedTransportOver h) (t.signedTransportOver h) where
  toFun := signedTransportOver h
  invFun G :=
    { F := (G.signedTransportOver h.symm).F
      F_one := (G.signedTransportOver h.symm).F_one
      isHomog_F := (G.signedTransportOver h.symm).isHomog_F
      isLin_F := (G.signedTransportOver h.symm).isLin_F
      map_q c := by
        simpa only [PreLInfAlgebroid.signedTransportOver_signedTransportOver] using
          (G.signedTransportOver h.symm).map_q c
      map_Q a c := by
        simpa only [PreLInfAlgebroid.signedTransportOver_signedTransportOver] using
          (G.signedTransportOver h.symm).map_Q a c }
  left_inv F := LInfHom.ext (F.signedTransportOver_signedTransportOver_F h)
  right_inv G := LInfHom.ext (G.signedTransportOver_signedTransportOver_F h.symm)

/-- The bijection is the signed transport. -/
theorem signedTransportOverEquiv_apply (F : LInfHom s t) :
    signedTransportOverEquiv s t h F = F.signedTransportOver h := rfl

end LInfHom

variable [IsScalarTower k A W] [IsScalarTower k A M] (h : 𝓐.IsOpposite 𝓐')

omit [Algebra ℚ k] in
/-- The same linear map is a strict morphism of the transported structures. -/
theorem IsStrictHom.signedTransportOver {p : W →ₗ[A] M} (hp : IsStrictHom s t p) :
    IsStrictHom (s.signedTransportOver h) (t.signedTransportOver h) p := by
  have h₁ (c : GSym 𝓦.gr) : GSym.map (p.restrictScalars k) hp.map_mem (aritySign 𝓦.gr c) =
      aritySign 𝓜.gr (GSym.map (p.restrictScalars k) hp.map_mem c) := by
    refine (GSym.map_map _ _ c).trans (Eq.trans ?_ (GSym.map_map _ _ c).symm)
    have e : p.restrictScalars k ∘ₗ (-LinearMap.id : W →ₗ[k] W) =
        (-LinearMap.id : M →ₗ[k] M) ∘ₗ p.restrictScalars k :=
      LinearMap.ext fun x ↦ map_neg p x
    congr 1
    simp only [e]
  refine ⟨hp.map_mem, fun c ↦ ?_, fun a c ↦ ?_⟩
  · rw [PreLInfAlgebroid.signedTransportOver_q, PreLInfAlgebroid.signedTransportOver_q, hp.map_q,
      h₁]
  · rw [PreLInfAlgebroid.signedTransportOver_Q, PreLInfAlgebroid.signedTransportOver_Q, hp.map_Q,
      h₁]

/-- The signed transport of a strict morphism is the strict morphism given by the same linear
map. -/
theorem IsStrictHom.signedTransportOver_toLInfHom {p : W →ₗ[A] M} (hp : IsStrictHom s t p) :
    hp.toLInfHom.signedTransportOver h = (hp.signedTransportOver h).toLInfHom :=
  LInfHom.ext <| LinearMap.ext fun c ↦ by
    change -p (letter 𝓦.gr (aritySign 𝓦.gr c)) = p (letter 𝓦.gr c)
    rw [letter_aritySign, map_neg, neg_neg]

end Morphisms

/-! ### The transport as an equivalence of categories -/

namespace LInfAlgebroidCat

variable {k A : Type u} [Field k] [CharZero k] [Ring A] [Algebra k A] {𝓐 𝓐' : Cdga k A}
  (h : 𝓐.IsOpposite 𝓐')

/-- **The signed transport as a functor** from the category of `L∞`-algebroids over `𝓐` to the
category of `L∞`-algebroids over the dg algebra `𝓐'` with the opposite differential. The underlying
graded module is not changed, and its differential gets the opposite sign. -/
@[simps]
noncomputable def signedTransportOver : LInfAlgebroidCat 𝓐 ⥤ LInfAlgebroidCat 𝓐' where
  obj X :=
    { carrier := X.carrier
      dg := X.dg.over h
      str := X.str.signedTransportOver h
      str_ι x := (X.str.signedTransportOver_q_ι h x).trans (congrArg Neg.neg (X.str_ι x)) }
  map F := LInfHom.signedTransportOver h F
  map_id X := LInfHom.signedTransportOver_id h X.str.toPreLInfAlgebroid
  map_comp F G := LInfHom.signedTransportOver_comp h G F

/-- The transport of an `L∞`-morphism is strict if and only if the given morphism is strict. -/
theorem isStrict_signedTransportOver_iff {X Y : LInfAlgebroidCat 𝓐} {F : X ⟶ Y} :
    IsStrict ((signedTransportOver h).map F) ↔ IsStrict F := by
  have h₁ : IsStrict ((signedTransportOver h).map F) ↔ ∀ c : GSym X.dg.gr,
      -F.F (aritySign X.dg.gr c) = -F.F (aritySign X.dg.gr (ι X.dg.gr (letter X.dg.gr c))) :=
    isStrict_iff
  rw [h₁, isStrict_iff]
  refine ⟨fun hF c ↦ ?_, fun hF c ↦ ?_⟩
  · have e := neg_injective (hF (aritySign X.dg.gr c))
    rwa [aritySign_aritySign, letter_aritySign, aritySign_ι, map_neg, map_neg, map_neg,
      neg_neg] at e
  · rw [hF, letter_aritySign, aritySign_ι, map_neg]

omit [CharZero k] in
/-- Two objects with the same underlying graded module are equal if their differentials and their
structures are equal. -/
private theorem obj_congr {W : Type u} [AddCommGroup W] [Module k W] [Module A W]
    [IsScalarTower k A W] {𝓦 : GrModule 𝓐 W} {d d' : W →ₗ[k] W} (hd : d = d')
    {h₁ h₂ h₃ h₁' h₂' h₃'} {s s' : LInfAlgebroid 𝓦} (hs : s = s') {h h'} :
    (⟨W, ⟨𝓦, d, h₁, h₂, h₃⟩, s, h⟩ : LInfAlgebroidCat 𝓐) = ⟨W, ⟨𝓦, d', h₁', h₂', h₃'⟩, s', h'⟩ := by
  subst hd hs
  rfl

/-- Two `L∞`-morphisms between equal structures are equal if their Taylor coefficients are equal. -/
private theorem hom_heq {W M : Type u} [AddCommGroup W] [Module k W] [Module A W] [AddCommGroup M]
    [Module k M] [Module A M] {𝓦 : GrModule 𝓐 W} {𝓜 : GrModule 𝓐 M} {s s' : PreLInfAlgebroid 𝓦}
    {t t' : PreLInfAlgebroid 𝓜} (hs : s = s') (ht : t = t') {F : LInfHom s t} {F' : LInfHom s' t'}
    (h : F.F = F'.F) : HEq F F' := by
  subst hs ht
  exact heq_of_eq (LInfHom.ext h)

/-- **The functors of the signed transport in the two directions are inverse to each other.** -/
theorem signedTransportOver_comp_signedTransportOver :
    signedTransportOver h ⋙ signedTransportOver h.symm = 𝟭 _ :=
  CategoryTheory.Functor.hext
    (fun X ↦ obj_congr (neg_neg X.dg.d) (X.str.signedTransportOver_signedTransportOver h))
      fun X Y F ↦ hom_heq (X.str.toPreLInfAlgebroid.signedTransportOver_signedTransportOver h)
        (Y.str.toPreLInfAlgebroid.signedTransportOver_signedTransportOver h)
          (LInfHom.signedTransportOver_signedTransportOver_F h F)

/-- **The signed transport over a dg algebra.** The category of `L∞`-algebroids over `𝓐` is
equivalent to the category of `L∞`-algebroids over the dg algebra `𝓐'` with the opposite
differential. -/
noncomputable def signedTransportOverEquivalence : LInfAlgebroidCat 𝓐 ≌ LInfAlgebroidCat 𝓐' :=
  .mk (signedTransportOver h) (signedTransportOver h.symm)
    (eqToIso (signedTransportOver_comp_signedTransportOver h).symm)
    (eqToIso (signedTransportOver_comp_signedTransportOver h.symm))

end LInfAlgebroidCat

end HolFol
