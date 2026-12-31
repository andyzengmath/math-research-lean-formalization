module

public import HolFol.Concentrated
public import HolFol.StrictFiber
public import HolFol.Classical
public import Mathlib.Algebra.LieRinehartAlgebra.Defs

/-!
# Modules of derivations and anchors over a commutative algebra

Let `A` be a commutative algebra over `k`, considered as a dg algebra in degree zero.

**Modules of derivations.** A module `L` of derivations of `A` which is closed under the commutator
is a Lie–Rinehart algebra. In the shifted convention it is an `L∞`-algebroid in degree `-1`, whose
only operations are the commutator and the action on `A` (`HolFol.LInfAlgebroid.ofDerivations`).

**Anchors.** The anchor of an `L∞`-algebroid over `A` is a linear map to the derivations of `A`
(`HolFol.PreLInfAlgebroid.anchor`). If the underlying module lies in negative degrees, then there
are no higher anchors (`HolFol.PreLInfAlgebroid.strictAnchor_of_neg`), and the anchor is a strict
morphism to each closed module of derivations which contains its values
(`HolFol.PreLInfAlgebroid.StrictAnchor.isStrictHom_anchor`).
-/

@[expose] public section

namespace HolFol

open DirectSum GSym

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-! ### Closed modules of derivations -/

/-- The Leibniz rule for the commutator of derivations in the first argument. -/
theorem smul_lie_derivation (X Y : Derivation k A A) (f : A) :
    ⁅f • X, Y⁆ = f • ⁅X, Y⁆ - Y f • X := by
  rw [← lie_skew, LieRinehartRing.leibniz_smul_right, Derivation.bracket_eq_fun, ← lie_skew X Y,
    smul_neg, neg_add, sub_eq_add_neg]

section Closed

variable (L : Submodule A (Derivation k A A))

/-- A module of derivations as a dg module in degree `-1`. -/
noncomputable def DGModule.ofDerivations : DGModule (Cdga.ofComm k A) L where
  gr := concGr k L (-1)
  smul_mem {i j a x} ha hx := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rw [zero_add]
      rcases mem_concGr.1 hx with rfl | rfl
      · exact mem_concGr.2 (.inl rfl)
      · rw [smul_zero]; exact zero_mem _
    · rw [zero_smul]; exact zero_mem _
  d := 0
  d_mem _ := zero_mem _
  d_smul _ _ := by simp [Cdga.ofComm]
  d_d _ := rfl

variable {L} in
theorem DGModule.mem_ofDerivations_gr {i : ℤ} {X : L} :
    X ∈ (DGModule.ofDerivations L).gr i ↔ i = -1 ∨ X = 0 := mem_concGr

variable (hL : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L)

/-- The operations of a closed module of derivations in the shifted convention: the commutator and
the action on the algebra. -/
noncomputable def derivationData : QuadData (DGModule.ofDerivations L).toGrModule where
  δ := 0
  B := LinearMap.mk₂ k (fun X Y ↦ ⟨⁅X.1, Y.1⁆, hL _ X.2 _ Y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (add_lie _ _ _)) (fun _ _ _ ↦ Subtype.ext (smul_lie _ _ _))
    (fun _ _ _ ↦ Subtype.ext (lie_add _ _ _)) (fun _ _ _ ↦ Subtype.ext (lie_smul _ _ _))
  R := LinearMap.mk₂ k (fun f X ↦ X.1 f)
    (fun _ _ X ↦ map_add X.1 _ _) (fun r f X ↦ X.1.map_smul r f)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  δ_mem _ := zero_mem _
  B_mem {i j X Y} hX hY := by
    rcases DGModule.mem_ofDerivations_gr.1 hX with rfl | rfl
    · rcases DGModule.mem_ofDerivations_gr.1 hY with rfl | rfl
      · exact DGModule.mem_ofDerivations_gr.2 (.inl rfl)
      · rw [map_zero]; exact zero_mem _
    · rw [map_zero]; exact zero_mem _
  R_mem {i j a X} ha hX := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rcases DGModule.mem_ofDerivations_gr.1 hX with rfl | rfl
      · exact Cdga.mem_ofComm_gr.2 (.inl rfl)
      · rw [map_zero]; exact zero_mem _
    · rw [map_zero]; exact zero_mem _
  B_symm i j X hX Y hY := by
    rcases DGModule.mem_ofDerivations_gr.1 hX with rfl | rfl
    · rcases DGModule.mem_ofDerivations_gr.1 hY with rfl | rfl
      · refine Subtype.ext ?_
        simp
      · rw [map_zero, LinearMap.map_zero₂, smul_zero]
    · rw [map_zero, LinearMap.zero_apply, map_zero, smul_zero]
  R_mul {i j a b} ha hb l X hX := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rcases Cdga.mem_ofComm_gr.1 hb with rfl | rfl
      · simp [Derivation.leibniz, add_comm]
      · simp
    · simp
  R_smul {i j a b} ha hb l X hX := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · simp
    · simp
  δ_smul _ _ := by simp [Cdga.ofComm]
  B_smul {i j a X} ha hX l Z hZ := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rcases DGModule.mem_ofDerivations_gr.1 hX with rfl | rfl
      · rcases DGModule.mem_ofDerivations_gr.1 hZ with rfl | rfl
        · refine Subtype.ext ?_
          simp [smul_lie_derivation, sub_eq_add_neg]
        · simp
      · simp
    · simp
  δ_δ _ := rfl
  δ_B _ _ := by simp
  B_B {i j X Y} hX hY Z := by
    rcases DGModule.mem_ofDerivations_gr.1 hX with rfl | rfl
    · rcases DGModule.mem_ofDerivations_gr.1 hY with rfl | rfl
      · have sign : ((-1 + 1) * -1 : ℤ).negOnePow = 1 := by simp
        rw [sign, Int.negOnePow_neg, Int.negOnePow_one, one_smul, Units.neg_smul, one_smul]
        refine Subtype.ext ?_
        change ⁅⁅X.1, Y.1⁆, Z.1⁆ + ⁅Y.1, ⁅X.1, Z.1⁆⁆ + -⁅X.1, ⁅Y.1, Z.1⁆⁆ = 0
        rw [leibniz_lie X.1, add_neg_cancel]
      · simp
    · simp
  d_R _ _ _ _ := by simp [Cdga.ofComm]
  R_R {m i a X} ha hX j Z hZ := by
    rcases Cdga.mem_ofComm_gr.1 ha with rfl | rfl
    · rcases DGModule.mem_ofDerivations_gr.1 hX with rfl | rfl
      · rcases DGModule.mem_ofDerivations_gr.1 hZ with rfl | rfl
        · simp only [LinearMap.mk₂_apply, Derivation.commutator_apply]
          simp only [mul_neg, mul_one, neg_neg, Int.negOnePow_one, Units.neg_smul, one_smul,
            Int.negOnePow_zero]
          ring
        · simp
      · simp
    · simp

/-- A closed module of derivations as an `L∞`-algebroid in degree `-1`. -/
noncomputable def LInfAlgebroid.ofDerivations :
    LInfAlgebroid (DGModule.ofDerivations L).toGrModule := (derivationData L hL).toLInfAlgebroid

namespace LInfAlgebroid

theorem ofDerivations_q_ι (X : L) : (ofDerivations L hL).q (ι _ X) = 0 :=
  (derivationData L hL).q_ι X

theorem ofDerivations_q_ι_mul (X : L) (c : GSym (DGModule.ofDerivations L).gr) :
    ((ofDerivations L hL).q (ι _ X * c) : Derivation k A A) = ⁅X.1, (letter _ c).1⁆ := by
  change (((derivationData L hL).q (ι _ X * c) : L) : Derivation k A A) = _
  rw [(derivationData L hL).q_ι_mul]
  simp [derivationData]

theorem ofDerivations_Q_ι (f : A) (X : L) : (ofDerivations L hL).Q f (ι _ X) = X.1 f := by
  have := (derivationData L hL).Q_ι_mul f X 1
  rw [mul_one, counit_one, one_smul] at this
  exact this

theorem strictAnchor_ofDerivations : (ofDerivations L hL).StrictAnchor := fun f X Y c ↦ by
  change (derivationData L hL).Q f _ = 0
  rw [(derivationData L hL).Q_ι_mul, counit_ι_mul, zero_smul]

/-- A derivation in `L` with zero anchor is zero. -/
theorem eq_zero_of_ofDerivations_Q (X : L) (hX : ∀ f, (ofDerivations L hL).Q f (ι _ X) = 0) :
    X = 0 :=
  Subtype.ext (Derivation.ext fun f ↦ (ofDerivations_Q_ι L hL f X).symm.trans (hX f))

end LInfAlgebroid

end Closed

/-! ### The anchor -/

namespace PreLInfAlgebroid

variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W}

/-- The anchor of an `L∞`-algebroid over an algebra in degree zero, as a linear map to the
derivations. -/
noncomputable def anchor (s : PreLInfAlgebroid 𝓦) : W →ₗ[A] Derivation k A A where
  toFun x := .mk' (s.Q.flip (ι 𝓦.gr x)) fun f g ↦ by
    have h := s.Q_mul (Cdga.mem_ofComm_gr_zero f) (Cdga.mem_ofComm_gr_zero g) (ι 𝓦.gr x)
    rw [zero_mul, Int.negOnePow_zero, one_smul, one_smul, add_comm] at h
    exact h
  map_add' x y := Derivation.ext fun f ↦ by simp
  map_smul' g x := Derivation.ext fun f ↦ by
    simpa using s.isLin_Q (Cdga.mem_ofComm_gr_zero f) (Cdga.mem_ofComm_gr_zero g) x 1

theorem anchor_apply (s : PreLInfAlgebroid 𝓦) (x : W) (f : A) : s.anchor x f = s.Q f (ι 𝓦.gr x) :=
  rfl

/-- The Chevalley–Eilenberg differential of a function vanishes on the words of degree different
from `-1`. -/
theorem Q_eq_zero_of_ne (s : PreLInfAlgebroid 𝓦) (f : A) {i : ℤ} (hi : i ≠ -1) {c : GSym 𝓦.gr}
    (hc : c ∈ GSym.gr 𝓦.gr i) : s.Q f c = 0 :=
  (Cdga.mem_ofComm_gr.1 (s.isHomog_Q (Cdga.mem_ofComm_gr_zero f) i c hc)).resolve_left (by lia)

/-- The anchor vanishes on the elements of degree different from `-1`. -/
theorem anchor_eq_zero_of_ne (s : PreLInfAlgebroid 𝓦) {i : ℤ} (hi : i ≠ -1) {x : W}
    (hx : x ∈ 𝓦.gr i) : s.anchor x = 0 :=
  Derivation.ext fun f ↦ s.Q_eq_zero_of_ne f hi (ι_mem_gr hx)

end PreLInfAlgebroid

/-- If a graded module is zero in all degrees `i ≥ 0`, then a product of `n` homogeneous letters is
zero or has degree at most `-n`. -/
theorem GSym.eq_zero_or_sum_le_of_word {W : Type*} [AddCommGroup W] [Module k W]
    {𝒲 : ℤ → Submodule k W} (neg : ∀ i, 0 ≤ i → 𝒲 i = ⊥) {l : List ℤ} {c : GSym 𝒲}
    (hc : Word l c) : c = 0 ∨ l.sum ≤ -l.length := by
  induction hc with
  | one => exact .inr (by simp)
  | @cons i x hx l c _ ih =>
    rcases lt_or_ge i 0 with hi | hi
    · refine ih.imp (fun h ↦ by rw [h, mul_zero]) fun h ↦ ?_
      rw [List.sum_cons, List.length_cons]
      lia
    · rw [neg i hi, Submodule.mem_bot] at hx
      exact .inl (by rw [hx, map_zero, zero_mul])

namespace PreLInfAlgebroid

variable {W : Type*} [AddCommGroup W] [Module k W] [Module A W] {𝓦 : GrModule (Cdga.ofComm k A) W}

/-- An `L∞`-algebroid on a module in negative degrees over an algebra in degree zero has no higher
anchors, because the values of these anchors have negative degree. -/
theorem strictAnchor_of_neg (neg : ∀ i, 0 ≤ i → 𝓦.gr i = ⊥) (s : PreLInfAlgebroid 𝓦) :
    s.StrictAnchor := by
  intro f x y c
  have h (n : ℕ) : ar 𝓦.gr (n + 1 + 1) ≤ LinearMap.ker (s.Q f) :=
    Submodule.span_le.2 fun c ⟨l, hl, hn⟩ ↦ by
      have hn : l.length = n + 1 + 1 := by simpa using hn
      rcases eq_zero_or_sum_le_of_word neg hl with rfl | h
      · exact zero_mem _
      · exact s.Q_eq_zero_of_ne f (by rw [List.map_id']; lia) (hl.mem_wt fun i ↦ i)
  exact LinearMap.congr_fun (f := s.Q f ∘ₗ mulι x ∘ₗ mulι y) (g := 0) (hom_ext_ar fun n c hc ↦
    h n (ι_mul_mem_ar_succ x (ι_mul_mem_ar_succ y hc))) c

/-- If there are no higher anchors, then the anchor is a strict morphism to each closed module of
derivations which contains its values. -/
theorem StrictAnchor.isStrictHom_anchor [IsScalarTower k A W] {s : PreLInfAlgebroid 𝓦}
    (h : s.StrictAnchor) {L : Submodule A (Derivation k A A)} (hL : ∀ X ∈ L, ∀ Y ∈ L, ⁅X, Y⁆ ∈ L)
    (hs : ∀ x, s.anchor x ∈ L) :
    IsStrictHom s (LInfAlgebroid.ofDerivations L hL).toPreLInfAlgebroid
      (s.anchor.codRestrict L hs) :=
  .of_injective_anchor h (LInfAlgebroid.strictAnchor_ofDerivations L hL)
    (fun _ _ hx ↦ DGModule.mem_ofDerivations_gr.2 <| or_iff_not_imp_left.2 fun hi ↦
      Subtype.ext (s.anchor_eq_zero_of_ne hi hx))
    (fun f x ↦ (LInfAlgebroid.ofDerivations_Q_ι L hL f (s.anchor.codRestrict L hs x)).symm)
    (LInfAlgebroid.eq_zero_of_ofDerivations_Q L hL)

/-- The anchor of a bracket with the first input `x` is the commutator of the anchor of `x` and the
anchor of `letter _ c`, the part of the remaining word `c` which has one letter. In particular it
vanishes if the number of inputs is not two. -/
theorem StrictAnchor.anchor_q [IsScalarTower k A W] {s : PreLInfAlgebroid 𝓦} (h : s.StrictAnchor)
    (x : W) (c : GSym 𝓦.gr) :
    s.anchor (s.q (ι _ x * c)) = ⁅s.anchor x, s.anchor (letter _ c)⁆ := by
  have h := (h.isStrictHom_anchor (L := ⊤) (fun _ _ _ _ ↦ Submodule.mem_top)
    fun _ ↦ Submodule.mem_top).map_q (ι _ x * c)
  rw [GSym.map_ι_mul] at h
  refine (congrArg Subtype.val h).trans ((LInfAlgebroid.ofDerivations_q_ι_mul _ _ _ _).trans ?_)
  rw [letter_map]
  rfl

/-- The anchor annihilates the values of the unary bracket. -/
theorem StrictAnchor.anchor_q_ι [IsScalarTower k A W] {s : PreLInfAlgebroid 𝓦}
    (h : s.StrictAnchor) (x : W) : s.anchor (s.q (ι _ x)) = 0 := by
  have h := h.anchor_q x 1
  rwa [mul_one, letter_one, map_zero, lie_zero] at h

/-- The anchor of a binary bracket is the commutator of the anchors. -/
theorem StrictAnchor.anchor_bracket [IsScalarTower k A W] {s : PreLInfAlgebroid 𝓦}
    (h : s.StrictAnchor) (x y : W) :
    s.anchor (s.q (ι _ x * ι _ y)) = ⁅s.anchor x, s.anchor y⁆ := by
  rw [h.anchor_q, letter_ι]

/-- The image of the anchor is closed under the commutator. -/
theorem StrictAnchor.lie_mem_range_anchor [IsScalarTower k A W] {s : PreLInfAlgebroid 𝓦}
    (h : s.StrictAnchor) : ∀ X ∈ LinearMap.range s.anchor, ∀ Y ∈ LinearMap.range s.anchor,
      ⁅X, Y⁆ ∈ LinearMap.range s.anchor := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.anchor_bracket x y⟩

end PreLInfAlgebroid

end HolFol
