module

public import GlobalResolutions.BalancedLeft
public import GlobalResolutions.BalancedHomExtension

@[expose] public section

/-!
# The forms-first maps and their commutator differential
-/

noncomputable section

namespace GlobalResolutions.Kernel.Balanced

variable {A B M N P L K H : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] [AddCommGroup P] [Module ℝ P]
  [AddCommGroup L] [Module ℝ L] [AddCommGroup K] [Module ℝ K] [AddCommGroup H] [Module ℝ H]
  {α : RingGrade A} {β : RingGrade B} {V : Right α M} {W : Right α N} {U : Right α P}
  (f : ScalarMap α β) (p : Extension V f ≃ₗ[ℝ] L)
  (q : Extension W f ≃ₗ[ℝ] K) (r : Extension U f ≃ₗ[ℝ] H)
  {m n : ℤ} {F : M →ₗ[ℝ] N} {G : N →ₗ[ℝ] P}

def leftMap (hF : Morphism V W m F) : L →ₗ[ℝ] K :=
  conjugate p q (extendMap f hF)

theorem leftMap_gen (hF : Morphism V W m F) (x : M) (b : B) :
    leftMap f p q hF (p (gen V f x b)) = q (gen W f (F x) b) := by
  rw [leftMap, conjugate_apply, extendMap_gen]

theorem leftMap_degree (hF : Morphism V W m F) {i : ℤ} {z : L}
    (hz : z ∈ ((totalGrade V f).transfer p).part i) :
    leftMap f p q hF z ∈ ((totalGrade W f).transfer q).part (i + m) :=
  conjugate_degree p q (G := totalGrade V f) (J := totalGrade W f)
    (extendMap_morphism f hF).degree hz

theorem leftMap_linear [Module B L] [Module B K]
    (hp : Interchanges (extend V f) p) (hq : Interchanges (extend W f) q)
    (hF : Morphism V W m F) {j : ℤ} {b : B} (hb : b ∈ β.grade.part j) (z : L) :
    leftMap f p q hF (b • z) = koszul (m * j) • b • leftMap f p q hF z :=
  hp.linear hq (extendMap_morphism f hF) hb z

theorem leftMap_id : leftMap f p p (Morphism.id V) = LinearMap.id := by
  rw [leftMap, extendMap_id, conjugate_id]

theorem leftMap_comp (hG : Morphism W U n G) (hF : Morphism V W m F) :
    leftMap f p r (hG.comp hF) = (leftMap f q r hG).comp (leftMap f p q hF) := by
  rw [leftMap, extendMap_comp, conjugate_comp p q r]
  rfl

theorem leftMap_homD (hF : Morphism V W m F) {d : Differential α}
    (D : Connection V d) (E : Connection W d) (e : Differential β) (h : f.Commutes d e) :
    leftMap f p q (hF.homD D E) =
      (leftD f q E e h).comp (leftMap f p q hF) -
        koszul m • (leftMap f p q hF).comp (leftD f p D e h) := by
  rw [leftMap, extendMap_homD, conjugate_homD]
  rfl

end GlobalResolutions.Kernel.Balanced
