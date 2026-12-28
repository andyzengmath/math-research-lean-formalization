module

public import HolFol.Example

/-!
# Strict transfer fails without surjectivity

This is the counterexample of Remark `rem:strict-transfer-counterexample`. Let `B = k[x, y]`. The dg
Lie algebroid `𝓛` has the generators `a, b, z` in degree `0` and `u` in degree `-1`, with `d u = z`,
the anchors `ρ a = ∂ₓ`, `ρ b = ∂_y`, `ρ z = ρ u = 0`, and the brackets `[a, b] = z`,
`[a, u] = [b, u] = 0`, where `z` is central. The inclusion of `B a ⊕ B b` with zero differential is
a quasi-isomorphism, and it is part of a linear deformation retraction. But there is no
`L∞`-algebroid on `B a ⊕ B b` for which the inclusion is a strict morphism, because `[a, b] = z`
does not lie in the image. So a quasi-isomorphism to a dg Lie algebroid is not enough for a strict
transfer, and the surjectivity of `p` cannot be omitted from `HolFol.exists_transfer`. The dg Lie
algebroid `𝓛` is not the target of an adapted resolution, because it has generators in two degrees.
-/

@[expose] public section

namespace HolFol

open DirectSum GSym TensorProduct MvPolynomial

namespace StrictTransfer

variable (k : Type*) [CommRing k]

/-- The differential `u ↦ z`, where `B a ⊕ B b ⊕ B z` is `B × B × B`. -/
noncomputable def dU : PlaneAlg k →ₗ[PlaneAlg k] PlaneAlg k × PlaneAlg k × PlaneAlg k :=
  LinearMap.inr _ _ _ ∘ₗ LinearMap.inr _ _ _

/-- The complex `B u → B a ⊕ B b ⊕ B z`, with elements `(f, g, h, w)` for
`f u + g a + h b + w z`. -/
noncomputable abbrev target :
    DGModule (Cdga.ofComm k (PlaneAlg k)) (PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k) :=
  DGModule.twoTerm k (dU k)

/-- The free module `B a ⊕ B b` in degree zero. -/
noncomputable abbrev source :
    DGModule (Cdga.ofComm k (PlaneAlg k)) (PlaneAlg k × PlaneAlg k) :=
  DGModule.ofModule k (PlaneAlg k) (PlaneAlg k × PlaneAlg k)

variable {k}

/-- The vector field `g ∂ₓ + h ∂_y`. -/
noncomputable def field (g h : PlaneAlg k) : Derivation k (PlaneAlg k) (PlaneAlg k) :=
  g • pderiv 0 + h • pderiv 1

theorem field_apply (g h c : PlaneAlg k) :
    field g h c = g * pderiv 0 c + h * pderiv 1 c := rfl

variable (k) in
/-- The anchor `f u + g a + h b + w z ↦ g ∂ₓ + h ∂_y`. -/
noncomputable def targetAnchor :
    PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k →ₗ[k] PlaneAlg k →ₗ[k] PlaneAlg k :=
  .mk₂ k (fun u c ↦ field u.2.1 u.2.2.1 c)
    (fun _ _ _ ↦ by simp only [field_apply, Prod.snd_add, Prod.fst_add]; ring)
    (fun _ _ _ ↦ by simp [field_apply])
    (fun _ _ _ ↦ map_add _ _ _)
    (fun _ _ _ ↦ Derivation.map_smul _ _ _)

theorem targetAnchor_apply (f g h w c : PlaneAlg k) :
    targetAnchor k (f, g, h, w) c = g * pderiv 0 c + h * pderiv 1 c := rfl

variable (k) in
/-- The bracket of `𝓛`. The vector fields `D` and `D'` of two elements act on the coefficients of
the other element, and the coefficient of `z` has the additional term `g h' - h g'`, which comes
from `[a, b] = z`. -/
noncomputable def targetBracket :
    PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k →ₗ[k]
      PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k →ₗ[k]
        PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k :=
  .mk₂ k (fun u v ↦
    let D := field u.2.1 u.2.2.1
    let D' := field v.2.1 v.2.2.1
    (D v.1 - D' u.1, D v.2.1 - D' u.2.1, D v.2.2.1 - D' u.2.2.1,
      D v.2.2.2 - D' u.2.2.2 + (u.2.1 * v.2.2.1 - u.2.2.1 * v.2.1)))
    (fun _ _ _ ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [field_apply] <;> ring)
    (fun _ _ _ ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [field_apply, smul_eq_C_mul] <;> ring)
    (fun _ _ _ ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [field_apply] <;> ring)
    (fun _ _ _ ↦ by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [field_apply, smul_eq_C_mul] <;> ring)

theorem targetBracket_apply (f g h w f' g' h' w' : PlaneAlg k) :
    targetBracket k (f, g, h, w) (f', g', h', w') =
      (g * pderiv 0 f' + h * pderiv 1 f' - (g' * pderiv 0 f + h' * pderiv 1 f),
        g * pderiv 0 g' + h * pderiv 1 g' - (g' * pderiv 0 g + h' * pderiv 1 g),
        g * pderiv 0 h' + h * pderiv 1 h' - (g' * pderiv 0 h + h' * pderiv 1 h),
        g * pderiv 0 w' + h * pderiv 1 w' - (g' * pderiv 0 w + h' * pderiv 1 w) +
          (g * h' - h * g')) := rfl

/-- A homogeneous element of `𝓛` has degree zero or `-1`, or it is zero. -/
theorem target_cases {i : ℤ} {f g h w : PlaneAlg k} (hu : (f, g, h, w) ∈ (target k).gr i) :
    i = 0 ∧ f = 0 ∨ i = -1 ∧ g = 0 ∧ h = 0 ∧ w = 0 ∨ f = 0 ∧ g = 0 ∧ h = 0 ∧ w = 0 := by
  have h := mem_twoTermGr.1 hu
  simp only [Prod.mk_eq_zero] at h
  lia

/-- The sign in the identities for two homogeneous elements of `𝓛` is `1`, unless the components of
degree zero of both elements are zero. -/
private theorem sign_eq_one_or {i j : ℤ} {f g h w f' g' h' w' : PlaneAlg k}
    (hu : (f, g, h, w) ∈ (target k).gr i) (hv : (f', g', h', w') ∈ (target k).gr j) :
    (i * j).negOnePow = 1 ∨ (g = 0 ∧ h = 0 ∧ w = 0) ∧ g' = 0 ∧ h' = 0 ∧ w' = 0 := by
  rcases target_cases hu with ⟨rfl, -⟩ | ⟨-, hu⟩ | ⟨-, hu⟩
  · exact .inl (by rw [zero_mul, Int.negOnePow_zero])
  all_goals
    rcases target_cases hv with ⟨rfl, -⟩ | ⟨-, hv⟩ | ⟨-, hv⟩
    · exact .inl (by rw [mul_zero, Int.negOnePow_zero])
    all_goals exact .inr ⟨hu, hv⟩

theorem targetBracket_mem {i j : ℤ} {u v : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k}
    (hu : u ∈ (target k).gr i) (hv : v ∈ (target k).gr j) :
    targetBracket k u v ∈ (target k).gr (i + j) := by
  obtain ⟨f, g, h, w⟩ := u
  obtain ⟨f', g', h', w'⟩ := v
  refine mem_twoTermGr.2 ?_
  rcases target_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    rcases target_cases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    simp [targetBracket_apply]

theorem targetAnchor_mem {i j : ℤ} {u : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k}
    {c : PlaneAlg k} (hu : u ∈ (target k).gr i) (hc : c ∈ (Cdga.ofComm k (PlaneAlg k)).gr j) :
    targetAnchor k u c ∈ (Cdga.ofComm k (PlaneAlg k)).gr (i + j) := by
  obtain ⟨f, g, h, w⟩ := u
  refine Cdga.mem_ofComm_gr.2 ?_
  rcases Cdga.mem_ofComm_gr.1 hc with rfl | rfl
  · rcases target_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      simp [targetAnchor_apply]
  · simp

/-- The Jacobi identity without signs, for all elements. -/
theorem targetBracket_jacobi (u v t : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k) :
    targetBracket k u (targetBracket k v t) =
      targetBracket k (targetBracket k u v) t + targetBracket k v (targetBracket k u t) := by
  obtain ⟨f, g, h, w⟩ := u
  obtain ⟨f', g', h', w'⟩ := v
  obtain ⟨f'', g'', h'', w''⟩ := t
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp [targetBracket_apply, pderiv_comm (1 : Fin 2) 0] <;> ring

variable (k) in
/-- The structure of a dg Lie algebroid on `𝓛`. Its values on the generators are
`StrictTransfer.targetAlgebroid_formulas`. -/
noncomputable def targetAlgebroid : DGLieAlgebroid (target k) where
  bracket := targetBracket k
  anchor := targetAnchor k
  bracket_mem := targetBracket_mem
  anchor_mem := targetAnchor_mem
  bracket_skew {i j u v} hu hv := by
    obtain ⟨f, g, h, w⟩ := u
    obtain ⟨f', g', h', w'⟩ := v
    rcases sign_eq_one_or hu hv with h | ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rw [h, one_smul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [targetBracket_apply]
      ring
    · simp [targetBracket_apply]
  jacobi {i j u v} hu hv t := by
    rw [targetBracket_jacobi]
    obtain ⟨f, g, h, w⟩ := u
    obtain ⟨f', g', h', w'⟩ := v
    rcases sign_eq_one_or hu hv with h | ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rw [h, one_smul]
    · obtain ⟨f'', g'', h'', w''⟩ := t
      simp [targetBracket_apply]
  d_bracket {i u} hu v := by
    obtain ⟨f, g, h, w⟩ := u
    obtain ⟨f', g', h', w'⟩ := v
    rcases target_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp [targetBracket_apply, dU]
  anchor_mul {i j u c} hu hc c' := by
    obtain ⟨f, g, h, w⟩ := u
    rcases Cdga.mem_ofComm_gr.1 hc with rfl | rfl
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
      simp [targetAnchor_apply]
      ring
    · simp
  anchor_smul c u c' := by
    obtain ⟨f, g, h, w⟩ := u
    simp [targetAnchor_apply]
    ring
  anchor_bracket {i j u v} hu hv c := by
    obtain ⟨f, g, h, w⟩ := u
    obtain ⟨f', g', h', w'⟩ := v
    rcases sign_eq_one_or hu hv with h | ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · rw [h, one_smul]
      simp [targetAnchor_apply, targetBracket_apply, pderiv_comm (1 : Fin 2) 0]
      ring
    · simp [targetAnchor_apply, targetBracket_apply]
  anchor_d {i u} _ c := by
    obtain ⟨f, g, h, w⟩ := u
    simp [targetAnchor_apply, dU, Cdga.ofComm]
  leibniz {i j u c} _ hc v := by
    obtain ⟨f, g, h, w⟩ := u
    obtain ⟨f', g', h', w'⟩ := v
    rcases Cdga.mem_ofComm_gr.1 hc with rfl | rfl
    · rw [mul_zero, Int.negOnePow_zero, one_smul]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [targetBracket_apply, targetAnchor_apply] <;> ring
    · simp

variable (k)

/-- The differential, the anchors and the brackets on the generators `u`, `a`, `b`, `z`. -/
theorem targetAlgebroid_formulas :
    let u : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k := (1, 0, 0, 0)
    let a : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k := (0, 1, 0, 0)
    let b : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k := (0, 0, 1, 0)
    let z : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k := (0, 0, 0, 1)
    let Λ := targetAlgebroid k
    ((target k).d u = z ∧ (target k).d a = 0 ∧ (target k).d b = 0 ∧ (target k).d z = 0) ∧
    (∀ f, Λ.anchor a f = pderiv 0 f ∧ Λ.anchor b f = pderiv 1 f ∧ Λ.anchor z f = 0 ∧
      Λ.anchor u f = 0) ∧
    Λ.bracket a b = z ∧ Λ.bracket a u = 0 ∧ Λ.bracket b u = 0 ∧ Λ.bracket a z = 0 ∧
      Λ.bracket b z = 0 ∧ Λ.bracket z u = 0 ∧ Λ.bracket u u = 0 := by
  simp [targetAlgebroid, targetBracket_apply, targetAnchor_apply, dU]

/-- The inclusion of `B a ⊕ B b`. -/
noncomputable def inc :
    PlaneAlg k × PlaneAlg k →ₗ[PlaneAlg k] PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k :=
  LinearMap.inr _ _ _ ∘ₗ LinearMap.prodMap .id (LinearMap.inl _ _ _)

theorem inc_apply (g h : PlaneAlg k) : inc k (g, h) = (0, g, h, 0) := rfl

/-- The inclusion is a quasi-isomorphism. -/
theorem isQuasiIso_inc : IsQuasiIso (source k) (target k) ((inc k).restrictScalars k) where
  map_mem i u hu := by
    obtain ⟨g, h⟩ := u
    rcases mem_concGr.1 hu with rfl | hu
    · exact mem_twoTermGr.2 ⟨.inr rfl, .inl rfl⟩
    · rw [hu, map_zero]
      exact zero_mem _
  map_d u := by
    change inc k 0 = (0, dU k 0)
    rw [map_zero, map_zero]
    rfl
  injective i u _ _ v _ huv := by
    obtain ⟨g, h⟩ := u
    obtain ⟨rfl, rfl, -⟩ : g = 0 ∧ h = 0 ∧ 0 = v.1 := by simpa [inc_apply, dU] using huv
    exact ⟨0, zero_mem _, rfl⟩
  surjective i v hv hdv := by
    obtain ⟨f, g, h, w⟩ := v
    have hf : f = 0 := by simpa [dU] using hdv
    subst hf
    rcases target_cases hv with ⟨rfl, -⟩ | ⟨-, rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩
    · exact ⟨(g, h), mem_concGr.2 (.inl rfl), rfl, (w, 0, 0, 0),
        mem_twoTermGr.2 ⟨.inl rfl, .inr rfl⟩, by simp [inc_apply, dU]⟩
    all_goals exact ⟨0, zero_mem _, map_zero _, 0, zero_mem _, by simp⟩

/-- The inclusion is part of a linear strong deformation retraction. The projection `π` has degree
zero, and the homotopy `η` has degree `-1`, sends `z` to `u` and is zero on the other generators. -/
theorem exists_retraction :
    ∃ (π : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k →ₗ[PlaneAlg k]
        PlaneAlg k × PlaneAlg k)
      (η : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k →ₗ[PlaneAlg k]
        PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k),
      (∀ i, ∀ x ∈ (target k).gr i, π x ∈ (source k).gr i) ∧
      (∀ i, ∀ x ∈ (target k).gr i, η x ∈ (target k).gr (i - 1)) ∧
      (∀ f g h w, η (f, g, h, w) = (w, 0, 0, 0)) ∧
      π ∘ₗ inc k = .id ∧ (∀ x, x - inc k (π x) = (target k).d (η x) + η ((target k).d x)) ∧
      (∀ x, π ((target k).d x) = 0) ∧ η ∘ₗ inc k = 0 ∧ π ∘ₗ η = 0 ∧ η ∘ₗ η = 0 := by
  let π : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k →ₗ[PlaneAlg k]
      PlaneAlg k × PlaneAlg k := LinearMap.prodMap .id (LinearMap.fst _ _ _) ∘ₗ LinearMap.snd _ _ _
  let η : PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k →ₗ[PlaneAlg k]
      PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k :=
    LinearMap.inl _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _
  have hπ (f g h w : PlaneAlg k) : π (f, g, h, w) = (g, h) := rfl
  have hη (f g h w : PlaneAlg k) : η (f, g, h, w) = (w, 0, 0, 0) := rfl
  refine ⟨π, η, fun i ⟨f, g, h, w⟩ hx ↦ ?_, fun i ⟨f, g, h, w⟩ hx ↦ ?_, hη, rfl,
    fun ⟨f, g, h, w⟩ ↦ ?_, fun _ ↦ rfl, rfl, rfl, rfl⟩
  · rw [hπ]
    exact mem_concGr.2 ((mem_twoTermGr.1 hx).2.imp_right fun h ↦ by simp_all)
  · rw [hη]
    exact mem_twoTermGr.2 ⟨(mem_twoTermGr.1 hx).2.imp (by omega) fun h ↦ by simp_all, .inr rfl⟩
  · simp [hπ, hη, inc_apply, dU]

/-- **There is no strict transfer along the inclusion.** No `L∞`-algebroid on the shift of
`B a ⊕ B b` makes the inclusion a strict morphism to the `L∞`-algebroid of `𝓛`. -/
theorem not_exists_isStrictHom [Nontrivial k]
    {ℓ : LInfAlgebroid (target k).shift.toGrModule} (hℓ : (targetAlgebroid k).IsShift ℓ) :
    ¬ ∃ s : LInfAlgebroid (source k).shift.toGrModule,
      IsStrictHom s.toPreLInfAlgebroid ℓ.toPreLInfAlgebroid (shiftHom _ (inc k)) := by
  rintro ⟨s, hs⟩
  have h := hs.map_q (ι _ (shift _ _ (1, 0)) * ι _ (shift _ _ (0, 1)))
  rw [map_mul (GSym.map _ hs.map_mem), map_ι, map_ι] at h
  have hab := hℓ.q_ι_mul_ι 0 (0, 1, 0, 0) (mem_twoTermGr.2 ⟨.inr rfl, .inl rfl⟩) (0, 0, 1, 0)
  rw [Int.negOnePow_zero, one_smul, (targetAlgebroid_formulas k).2.2.1] at hab
  -- the coefficient of `z` is zero on the left and one on the right
  exact zero_ne_one (α := PlaneAlg k) (congr_arg (fun u ↦
    ((shift (Cdga.ofComm k (PlaneAlg k)) (PlaneAlg k × PlaneAlg k × PlaneAlg k × PlaneAlg k)).symm
      u).2.2.2) (h.trans hab))

end StrictTransfer

end HolFol
