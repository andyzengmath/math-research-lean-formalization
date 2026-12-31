module

public import GlobalResolutions.BalancedHom

@[expose] public section

/-!
# Transport of a grading and its differential operators
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {M N P L K H : Type*}
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] [AddCommGroup P] [Module ℝ P]
  [AddCommGroup L] [Module ℝ L] [AddCommGroup K] [Module ℝ K] [AddCommGroup H] [Module ℝ H]

/-- Take each homogeneous piece to its image under an equivalence. -/
def Grading.transfer (G : Grading M) (p : M ≃ₗ[ℝ] L) : Grading L where
  part i := (G.part i).map p.toLinearMap
  decomp := by
    let _ := G.decomp
    have hi := DirectSum.Decomposition.isInternal G.part
    apply DirectSum.IsInternal.chooseDecomposition
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact hi.submodule_iSupIndep.map_orderIso (Submodule.orderIsoMapComap p)
    · rw [← Submodule.map_iSup, hi.submodule_iSup_eq_top, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr p.surjective

theorem Grading.mem_transfer (G : Grading M) (p : M ≃ₗ[ℝ] L) {n : ℤ} {y : L} :
    y ∈ (G.transfer p).part n ↔ p.symm y ∈ G.part n := by
  change y ∈ (G.part n).map p.toLinearMap ↔ _
  constructor
  · rintro ⟨x, hx, rfl⟩
    change p.symm (p x) ∈ G.part n
    rwa [p.symm_apply_apply]
  · exact fun hy => ⟨p.symm y, hy, p.apply_symm_apply y⟩

variable (p : M ≃ₗ[ℝ] L) (q : N ≃ₗ[ℝ] K) (r : P ≃ₗ[ℝ] H)

def conjugate (F : M →ₗ[ℝ] N) : L →ₗ[ℝ] K :=
  (q.toLinearMap.comp F).comp p.symm.toLinearMap

theorem conjugate_apply (F : M →ₗ[ℝ] N) (x : M) :
    conjugate p q F (p x) = q (F x) := by
  change q (F (p.symm (p x))) = _
  rw [p.symm_apply_apply]

theorem conjugate_degree {G : Grading M} {J : Grading N} {F : M →ₗ[ℝ] N} {m : ℤ}
    (hF : ∀ {i : ℤ} {x}, x ∈ G.part i → F x ∈ J.part (i + m))
    {i : ℤ} {y : L} (hy : y ∈ (G.transfer p).part i) :
    conjugate p q F y ∈ (J.transfer q).part (i + m) :=
  Submodule.mem_map.mpr ⟨_, hF ((G.mem_transfer p).mp hy), rfl⟩

theorem conjugate_id : conjugate p p LinearMap.id = LinearMap.id := by
  apply LinearMap.ext
  exact fun y => p.apply_symm_apply y

theorem conjugate_comp (G : N →ₗ[ℝ] P) (F : M →ₗ[ℝ] N) :
    conjugate p r (G.comp F) = (conjugate q r G).comp (conjugate p q F) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := p.surjective y
  rw [LinearMap.comp_apply, conjugate_apply, conjugate_apply, conjugate_apply]
  rfl

theorem conjugate_square {D : M →ₗ[ℝ] M} (h : ∀ x, D (D x) = 0) (y : L) :
    conjugate p p D (conjugate p p D y) = 0 := by
  obtain ⟨x, rfl⟩ := p.surjective y
  rw [conjugate_apply, conjugate_apply, h, map_zero]

variable {A : Type*} [Ring A] [Algebra ℝ A] {α : RingGrade A} {d : Differential α}
  {V : Right α M} {W : Right α N}

theorem conjugate_homD (m : ℤ) (D : Connection V d) (E : Connection W d) (F : M →ₗ[ℝ] N) :
    conjugate p q (homD m D E F) =
      (conjugate q q E.toLinearMap).comp (conjugate p q F) -
        koszul m • (conjugate p q F).comp (conjugate p p D.toLinearMap) := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := p.surjective y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    conjugate_apply, homD_apply, map_sub, map_zsmul]

end GlobalResolutions.Kernel.Balanced
