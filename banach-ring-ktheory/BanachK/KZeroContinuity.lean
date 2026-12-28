module

public import BanachK.ApproxColimit
public import BanachK.Idempotents
public import BanachK.MatrixNorm

/-!
# Continuity of `K₀` along approximate colimits

Matrix rings over an approximate colimit form an approximate colimit (`ApproxColimit.matrix`). For
complete rings it follows that a class in `K₀(B)` comes from some stage
(`ApproxColimit.exists_kZero_map_eq`), and that a class at one stage which vanishes in `K₀(B)`
vanishes at a later stage (`ApproxColimit.exists_kZero_map_eq_zero`).

For the first, an idempotent over `B` is approximated by an element of some stage. At a later stage
this element satisfies the norm bounds under which it can be corrected to an idempotent. The image
of this idempotent is close to the given one, hence conjugate to it. For the second, an equivalence
over `B` is turned into a conjugation by a matrix `whitehead u v`. An approximation of this matrix
at some stage is corrected so that it intertwines the two idempotents exactly (`intertwiner`), and
it becomes invertible at a later stage.
-/

@[expose] public section

namespace BanachK

open Matrix CategoryTheory
open scoped Matrix.Norms.Operator

universe v w u

namespace ApproxColimit

variable {J : Type w} [Category.{v} J] [IsFiltered J] {A : J → Type u} [∀ i, NormedRing (A i)]
  {B : Type*} [NormedRing B] {f : ∀ ⦃i j : J⦄, (i ⟶ j) → A i →+* A j} {g : ∀ i, A i →+* B}

/-- Matrix rings over an approximate colimit form an approximate colimit. -/
theorem matrix (h : ApproxColimit A f g) (N : Type) [Fintype N] [DecidableEq N] :
    ApproxColimit (fun i ↦ Matrix N N (A i)) (fun _ _ φ ↦ (f φ).mapMatrix)
      (fun i ↦ (g i).mapMatrix) where
  map_map i j k φ ψ x := by ext a b; exact h.map_map φ ψ (x a b)
  to_map i j φ x := by ext a b; exact h.to_map φ (x a b)
  norm_map_le i j φ x := norm_matrixMap_le _ (h.norm_map_le φ) x
  norm_to_le i x := norm_matrixMap_le _ (h.norm_to_le i) x
  exists_near b ε hε := by
    have hc : Continuous fun y : N × N → B ↦ (Matrix.of fun a c ↦ y (a, c) : Matrix N N B) :=
      continuous_matrix fun a c ↦ continuous_apply (a, c)
    obtain ⟨i, -, x, hx⟩ := h.exists_mem_of_isOpen IsFiltered.nonempty.some
      (U := {y : N × N → B | ‖(Matrix.of fun a c ↦ y (a, c) : Matrix N N B) - b‖ < ε})
      (isOpen_lt (hc.sub continuous_const).norm continuous_const)
      ⟨fun k ↦ b k.1 k.2, by
        change ‖b - b‖ < ε
        rwa [sub_self, norm_zero]⟩
    exact ⟨i, Matrix.of fun a c ↦ x (a, c), hx⟩
  exists_norm_lt {i} x ε hx := by
    rw [Matrix.linfty_opNorm_def] at hx
    simp only [Matrix.linfty_opNorm_def]
    exact h.exists_apply_nnNorm_lt (fun k : N × N ↦ x k.1 k.2)
      (Φ := fun t ↦ Finset.univ.sup fun a ↦ ∑ c, t (a, c)) (by fun_prop)
      (fun s t hst ↦ Finset.sup_mono_fun fun a _ ↦ Finset.sum_le_sum fun c _ ↦ hst (a, c)) hx

section Injectivity

variable [∀ i, CompleteSpace (A i)]

/-- Idempotents of one stage which become conjugate in `B` become conjugate at a later stage. -/
theorem exists_isConj (h : ApproxColimit A f g) {i : J} {p q : A i} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (hc : IsConj (g i p) (g i q)) :
    ∃ (j : J) (φ : i ⟶ j), IsConj (f φ p) (f φ q) := by
  obtain ⟨w, hw⟩ := hc
  -- approximate `w` and its inverse by `x 0` and `x 1`, and correct `x 0` to `z`
  have hc : Continuous fun y : Fin 2 → B ↦ intertwiner (g i p) (g i q) (y 0) := by
    unfold intertwiner
    fun_prop
  obtain ⟨k, φ, x, hx₁, hx₂⟩ := h.exists_mem_of_isOpen i
    (U := {y : Fin 2 → B | ‖1 - intertwiner (g i p) (g i q) (y 0) * y 1‖ < 1 ∧
      ‖1 - y 1 * intertwiner (g i p) (g i q) (y 0)‖ < 1})
    ((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const))
    ⟨![w.val, w⁻¹.val], by simp [intertwiner_eq_self (hp.map (g i)) hw.eq]⟩
  let z := intertwiner (f φ p) (f φ q) (x 0)
  have hz : g k z = intertwiner (g i p) (g i q) (g k (x 0)) := by
    rw [map_intertwiner, h.to_map, h.to_map]
  -- at a later stage `z * x 1` and `x 1 * z` are close to `1`, so `z` is invertible
  obtain ⟨l, ψ, hψ⟩ := h.exists_norm_lt_family ![1 - z * x 1, 1 - x 1 * z] (ε := fun _ ↦ 1) (by
    simpa [Fin.forall_fin_two, hz] using ⟨hx₁, hx₂⟩)
  have hunit (a : A k) (ha : ‖f ψ (1 - a)‖ < 1) : IsUnit (f ψ a) := by
    simpa only [map_sub, map_one, sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one ha
  have h₁ := hunit (z * x 1) (hψ 0)
  have h₂ := hunit (x 1 * z) (hψ 1)
  rw [map_mul] at h₁ h₂
  obtain ⟨z', hz'⟩ : IsUnit (f ψ z) := isUnit_iff_exists_and_exists.2
    ⟨⟨_, by rw [← mul_assoc]; exact h₁.mul_val_inv⟩, ⟨_, by rw [mul_assoc]; exact h₂.val_inv_mul⟩⟩
  refine ⟨l, φ ≫ ψ, z', ?_⟩
  rw [SemiconjBy, hz', ← h.map_map, ← h.map_map, ← map_mul, ← map_mul,
    intertwiner_mul (hp.map (f φ)) (hq.map (f φ))]

/-- Idempotents at one stage which become equivalent over `B` become equivalent at a later
stage. -/
theorem exists_idemEquiv (h : ApproxColimit A f g) {i : J} {m n : Type} [Fintype m] [Fintype n]
    {p : Matrix m m (A i)} {q : Matrix n n (A i)} (hp : IsIdempotentElem p)
    (hq : IsIdempotentElem q) (he : IdemEquiv (p.map (g i)) (q.map (g i))) :
    ∃ (j : J) (φ : i ⟶ j), IdemEquiv (p.map (f φ)) (q.map (f φ)) := by
  classical
  obtain ⟨v, u, hvu, huv⟩ := he
  have hP : IsIdempotentElem (fromBlocks p 0 0 (0 : Matrix n n (A i))) :=
    isIdempotentElem_fromBlocks hp .zero
  have hQ : IsIdempotentElem (fromBlocks (0 : Matrix m m (A i)) 0 0 q) :=
    isIdempotentElem_fromBlocks .zero hq
  -- `p ⊕ 0` and `0 ⊕ q` are conjugate over `B`, hence at a later stage
  obtain ⟨j, φ, hφ⟩ := (h.matrix (m ⊕ n)).exists_isConj hP hQ ⟨whitehead u v, by
    simpa [SemiconjBy, map_fromBlocks_diag] using
      whitehead_conj (isIdempotentElem_map (g i) hp) (isIdempotentElem_map (g i) hq) hvu huv⟩
  have e : IdemEquiv (fromBlocks (p.map (f φ)) 0 0 (0 : Matrix n n (A j)))
      (fromBlocks (0 : Matrix m m (A j)) 0 0 (q.map (f φ))) := by
    simpa [map_fromBlocks_diag] using IdemEquiv.of_isConj (isIdempotentElem_map (f φ) hP) hφ
  have hp' := isIdempotentElem_map (f φ) hp
  have hq' := isIdempotentElem_map (f φ) hq
  exact ⟨j, φ, ((IdemEquiv.fromBlocks_zero hp').symm.trans hp'
    (isIdempotentElem_fromBlocks .zero hq') e).trans hp' hq' (.zero_fromBlocks hq')⟩

/-- **Continuity of `K₀`, injectivity.** -/
theorem exists_kZero_map_eq_zero (h : ApproxColimit A f g) {i : J} (x : KZero (A i))
    (hx : KZero.map (g i) x = 0) : ∃ (j : J) (φ : i ⟶ j), KZero.map (f φ) x = 0 := by
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub x
  obtain ⟨a, ha⟩ := (KZero.map_cls_sub_free_eq_zero_iff _ hp k).1 hx
  obtain ⟨j, φ, hφ⟩ := h.exists_idemEquiv (isIdempotentElem_fromBlocks hp .one)
    (isIdempotentElem_fromBlocks .one .one) ha
  exact ⟨j, φ, (KZero.map_cls_sub_free_eq_zero_iff _ hp k).2 ⟨a, hφ⟩⟩

end Injectivity

section Surjectivity

variable [∀ i, CompleteSpace (A i)] [CompleteSpace B]

/-- An idempotent of `B` is conjugate to the image of an idempotent of some stage. -/
theorem exists_conj_idempotent (h : ApproxColimit A f g) {p : B} (hp : IsIdempotentElem p) :
    ∃ (i : J) (q : A i), IsIdempotentElem q ∧ IsConj (g i q) p := by
  obtain ⟨η, hη, hη'⟩ := exists_pos_two_mul_add_sq_lt_one ‖p‖
  obtain ⟨ε, hε, H⟩ := exists_idempotent_near.{u} (‖2 * p - 1‖ + 1) (half_pos hη)
  -- approximate `p` at some stage
  obtain ⟨i, -, x, hx₁, hx₂, hx₃⟩ := h.exists_mem_of_isOpen IsFiltered.nonempty.some
    (U := {b : Unit → B | ‖b () * b () - b ()‖ < ε ∧ ‖2 * b () - 1‖ < ‖2 * p - 1‖ + 1 ∧
      ‖b () - p‖ < η / 2})
    ((isOpen_lt (by fun_prop) continuous_const).and
      ((isOpen_lt (by fun_prop) continuous_const).and
        (isOpen_lt (by fun_prop) continuous_const)))
    ⟨fun _ ↦ p, by simpa [hp.eq] using ⟨hε, hη⟩⟩
  -- the first two bounds hold at a later stage, where the lifting series applies
  obtain ⟨j, φ, hφ⟩ := h.exists_norm_lt_family ![x () * x () - x (), 2 * x () - 1]
    (ε := ![ε, ‖2 * p - 1‖ + 1]) (by
      simpa [Fin.forall_fin_two, two_mul] using And.intro hx₁ hx₂)
  obtain ⟨hφ₁, hφ₂⟩ : ‖f φ (x ()) * f φ (x ()) - f φ (x ())‖ < ε ∧
      ‖2 * f φ (x ()) - 1‖ < ‖2 * p - 1‖ + 1 := by simpa [Fin.forall_fin_two, two_mul] using hφ
  obtain ⟨q, hq, hq'⟩ := H (f φ (x ())) hφ₂.le hφ₁
  have hnear : ‖g j q - p‖ < η := by
    have e : g j q - p = g j (q - f φ (x ())) + (g i (x ()) - p) := by
      rw [map_sub, h.to_map]; abel
    rw [e]
    have h₁ := norm_add_le (g j (q - f φ (x ()))) (g i (x ()) - p)
    have h₂ := h.norm_to_le j (q - f φ (x ()))
    linarith
  exact ⟨j, q, hq, isConj_of_near (hq.map (g j)) hp (by
    have h₀ := norm_nonneg (g j q - p)
    nlinarith [mul_le_mul_of_nonneg_left hnear.le (norm_nonneg p), pow_le_pow_left₀ h₀ hnear.le 2])⟩

/-- **Continuity of `K₀`, surjectivity.** -/
theorem exists_kZero_map_eq (h : ApproxColimit A f g) (y : KZero B) :
    ∃ (i : J) (x : KZero (A i)), KZero.map (g i) x = y := by
  obtain ⟨n, p, hp, k, rfl⟩ := KZero.exists_eq_cls_sub y
  obtain ⟨i, q, hq, hc⟩ := (h.matrix (Fin n)).exists_conj_idempotent hp
  refine ⟨i, KZero.cls q hq - KZero.free _ k, ?_⟩
  rw [map_sub, KZero.map_free, KZero.map_cls]
  congr 1
  exact KZero.cls_eq_of_equiv _ _ (.of_isConj (isIdempotentElem_map _ hq) hc)

end Surjectivity

end ApproxColimit

end BanachK
