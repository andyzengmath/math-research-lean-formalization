module

public import GlobalResolutions.CEWordProducts

@[expose] public section

/-!
# Signed expansion under a compatible contraction action
-/

noncomputable section

namespace GlobalResolutions.Kernel.CE

variable {G : ℕ → Type*} {n : ℕ}
variable (A : Type*) [CommRing A] [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]

private theorem sum_assignments (F : (Fin (n + 1) → Bool) → A) :
    (∑ c, F c) = (∑ c : Fin n → Bool, F (Fin.snoc c true)) +
      ∑ c : Fin n → Bool, F (Fin.snoc c false) := by
  rw [← (Fin.snocEquiv (n := n) (fun _ => Bool)).sum_comp F,
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.snocEquiv_apply]

private theorem left_sign (s l q d : ℤ) :
    koszul (s + q * d + q * (l + d)) = koszul (s + q * l) := by
  rw [mul_add, add_add_add_comm, koszul_add, koszul_add (q * d), koszul_sq, mul_one]

private theorem right_sign (s p q d : ℤ) :
    koszul (s + q * p) = koszul (d * p) * koszul (s + (q - d) * p) := by
  rw [← koszul_add, add_left_comm _ s, ← add_mul, add_sub_cancel]

variable {A} {E : ℕ → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module A (E i)]

/-- Expansion of a product against a word under contraction in the last slot.
The second cochain crosses the entire left subword in the tensor evaluation. -/
theorem pair_mul_word
    (P : Split A E →ₗ[A] Split A G →ₗ[A] A)
    (D : ∀ i, G i → Module.End A (Split A E))
    (hOne : ∀ f g, P (f * g) 1 = P f 1 * P g 1)
    (hOrtho : ∀ {p q f c}, Homogeneous A E p f → Homogeneous A G q c → p ≠ q → P f c = 0)
    (hLast : ∀ i (x : G i) f c, P f (c * symbol A G i x) = P (D i x f) c)
    (hDegree : ∀ i (x : G i) {p f}, Homogeneous A E p f →
      Homogeneous A E (p - degree i) (D i x f))
    (hLeib : ∀ i (x : G i) {p f}, Homogeneous A E p f → ∀ g,
      D i x (f * g) = D i x f * g + koszul (degree i * p) • (f * D i x g))
    {p q : ℤ} {f g : Split A E} (hf : Homogeneous A E p f) (hg : Homogeneous A E q g)
    (w : Fin n → Σ i, G i) :
    P (f * g) (word A w) = ∑ c : Fin n → Bool,
      koszul (cross w c + q * leftWt w c) • (P f (leftWord A w c) * P g (rightWord A w c)) := by
  induction w using Fin.snocInduction generalizing p q f g with
  | elim0 => simp [word, leftWord, rightWord, cross, leftWt, hOne]
  | snoc w x ih =>
    rw [word_snoc, hLast, hLeib _ _ hf, map_add, map_zsmul, LinearMap.add_apply,
      LinearMap.smul_apply, ih (hDegree _ _ hf) hg, ih hf (hDegree _ _ hg),
      Finset.smul_sum, sum_assignments]
    congr 1
    · refine Finset.sum_congr rfl ?_
      intro c _
      simp only [leftWord_snoc, rightWord_snoc, cross_snoc, leftWt_snoc, ite_true,
        Bool.true_eq_false, ite_false, mul_one, hLast]
      by_cases hq : q = rightWt w c
      · rw [← hq, left_sign]
      · simp only [hOrtho hg (homogeneous_rightWord A w c) hq, mul_zero, smul_zero]
    · refine Finset.sum_congr rfl ?_
      intro c _
      simp only [leftWord_snoc, rightWord_snoc, cross_snoc, leftWt_snoc, ite_true,
        Bool.false_eq_true, ite_false, mul_one, add_zero, hLast]
      by_cases hp : p = leftWt w c
      · rw [← hp, right_sign (cross w c) p q (degree x.1), mul_smul]
      · simp only [hOrtho hf (homogeneous_leftWord A w c) hp, zero_mul, smul_zero]

end GlobalResolutions.Kernel.CE
