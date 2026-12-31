module

public import GlobalResolutions.CEPieceProjection
public import GlobalResolutions.CELowDegrees

@[expose] public section

/-!
# The dual with finite weight support

An orthogonal pairing that is perfect in each nonnegative weight
identifies the split algebra with the functionals supported in finitely
many weights. Each functional supplies its own upper bound.
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {A : Type*} [CommRing A] {E : ℕ → Type*} {G : ℕ → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]
    [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (P : Split A E →ₗ[A] Split A G →ₗ[A] A)

/-- Restrict the two entries of a pairing to the same weight. -/
def onPieces (d : ℤ) : piece A E d →ₗ[A] piece A G d →ₗ[A] A :=
  P.domRestrict₁₂ (piece A E d) (piece A G d)

theorem onPieces_apply (d : ℤ) (f : piece A E d) (c : piece A G d) :
    onPieces P d f c = P f.val c.val := rfl

variable (A G) in
/-- Functionals on the split algebra vanishing above a finite weight. -/
def finiteDual : Submodule A (Split A G →ₗ[A] A) where
  carrier := {L | ∃ n : ℕ, ∀ {d x}, (n : ℤ) < d → Homogeneous A G d x → L x = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' {L M} hL hM := by
    obtain ⟨m, hm⟩ := hL
    obtain ⟨n, hn⟩ := hM
    refine ⟨max m n, ?_⟩
    intro d x hd hx
    rw [LinearMap.add_apply, hm (by omega) hx, hn (by omega) hx, zero_add]
  smul_mem' a L hL := by
    obtain ⟨n, hn⟩ := hL
    refine ⟨n, ?_⟩
    intro d x hd hx
    rw [LinearMap.smul_apply, hn hd hx, smul_zero]

variable [Algebra ℝ A]
    (horth : ∀ {p q f c}, Homogeneous A E p f → Homogeneous A G q c → p ≠ q → P f c = 0)

include horth

theorem pair_mem_finiteDual (f : Split A E) : P f ∈ finiteDual A G := by
  induction f using (grading A E).grade.induction with
  | hom p f hf =>
    refine ⟨p.toNat, ?_⟩
    intro q c hq hc
    exact horth ((mem_grading A E).mp hf) hc (by omega)
  | add f g hf hg =>
    rw [map_add]
    exact (finiteDual A G).add_mem hf hg

/-- Evaluation against a homogeneous argument sees just the matching projection. -/
theorem onPieces_projectPiece (f : Split A E) {d : ℤ} (c : piece A G d) :
    onPieces P d (projectPiece A E d f) c = P f c.val := by
  induction f using (grading A E).grade.induction with
  | hom p f hf =>
    have h := (mem_grading A E).mp hf
    by_cases hp : p = d
    · subst p
      rw [projectPiece_self A E (⟨f, h⟩ : piece A E d)]
      rfl
    · rw [projectPiece_other A E h hp, LinearMap.map_zero₂,
        horth h ((mem_piece A G).mp c.property) hp]
  | add f g hf hg =>
    rw [map_add, LinearMap.map_add₂, hf, hg, LinearMap.map_add₂]

variable (hperfect : ∀ n : ℕ, Function.Bijective (onPieces P n))

include hperfect

private theorem pair_injective : Function.Injective P := by
  intro f g h
  let _ : DirectSum.Decomposition (part A E) := (grading A E).grade.decomp
  apply (DirectSum.decompose (part A E)).injective
  apply DFinsupp.ext
  intro d
  change projectPiece A E d f = projectPiece A E d g
  rcases lt_or_ge d 0 with hd | hd
  · apply Subtype.ext
    rw [((mem_piece A E).mp (projectPiece A E d f).property).neg hd,
      ((mem_piece A E).mp (projectPiece A E d g).property).neg hd]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  apply (hperfect n).injective
  apply LinearMap.ext
  intro c
  rw [onPieces_projectPiece P horth, onPieces_projectPiece P horth, h]

private theorem exists_pair_eq (L : finiteDual A G) : ∃ f, P f = L.val := by
  obtain ⟨n, hn⟩ := L.property
  have hr (i : ℕ) := (hperfect i).surjective (L.val.domRestrict (piece A G i))
  let u (i : ℕ) : piece A E i := (hr i).choose
  refine ⟨∑ i ∈ Finset.range (n + 1), (u i).val, ?_⟩
  apply LinearMap.ext
  intro c
  induction c using (grading A G).grade.induction with
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | hom d c hc =>
    have h := (mem_grading A G).mp hc
    rcases lt_or_ge d 0 with hd | hd
    · rw [h.neg hd, map_zero, map_zero]
    obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    have hj : P (u j).val c = L.val c :=
      LinearMap.congr_fun (hr j).choose_spec (⟨c, h⟩ : piece A G j)
    rw [LinearMap.map_sum₂, Finset.sum_eq_single j]
    · exact hj
    · intro i _ hij
      exact horth ((mem_piece A E).mp (u i).property) h (by omega)
    · intro hmem
      rw [Finset.mem_range] at hmem
      exact hj.trans (hn (by omega) h)

theorem pair_finiteDual_bijective :
    Function.Bijective (P.codRestrict (finiteDual A G) (pair_mem_finiteDual P horth)) := by
  constructor
  · intro f g h
    exact pair_injective P horth hperfect (congrArg Subtype.val h)
  · intro L
    obtain ⟨f, hf⟩ := exists_pair_eq P horth hperfect L
    exact ⟨f, Subtype.ext hf⟩

/-- A perfect pairing in each weight identifies the algebra with the finite dual. -/
def finiteDualEquiv : Split A E ≃ₗ[A] finiteDual A G :=
  LinearEquiv.ofBijective _ (pair_finiteDual_bijective P horth hperfect)

theorem finiteDualEquiv_apply (f : Split A E) (c : Split A G) :
    (finiteDualEquiv P horth hperfect f).val c = P f c := rfl

end GlobalResolutions.Kernel.CE
