module

public import GlobalResolutions.NormalSeries

@[expose] public section

/-!
# Counting kernel words and labeled derivatives

In Lemma 9.5 the connection slots have form degree one and hence zero
surplus. The higher structure slots each consume at least one unit of surplus.
After recording the positions and types of the higher and morphism slots,
derivatives can be assigned independently to all positions of the word.
-/

namespace GlobalResolutions.NormalSeries.WordCount

variable {L : Type*} {p k d n H N : ℕ}

/-- Each higher slot consumes at least one unit of surplus, even if some
morphism slots also have degree greater than one. -/
theorem higher_lt (degree : Fin N → ℕ) (place : Fin H ↪ Fin N)
    (positive : ∀ i, 1 ≤ degree i) (higher : ∀ i, 2 ≤ degree (place i))
    (surplus : 1 + ∑ i, ((degree i : ℤ) - 1) = (p : ℤ)) : H < p := by
  have h : (H : ℤ) ≤ ∑ i, ((degree i : ℤ) - 1) := by
    calc
      (H : ℤ) = ∑ _i : Fin H, (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin H, ((degree (place i) : ℤ) - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have := higher i
        omega
      _ = ∑ j ∈ Finset.univ.map place, ((degree j : ℤ) - 1) := by
        rw [Finset.sum_map]
      _ ≤ ∑ i, ((degree i : ℤ) - 1) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun i => ?_
        have := positive i
        omega
  omega

theorem higher_le (degree : Fin N → ℕ) (place : Fin H ↪ Fin N)
    (positive : ∀ i, 1 ≤ degree i) (higher : ∀ i, 2 ≤ degree (place i))
    (surplus : 1 + ∑ i, ((degree i : ℤ) - 1) = (p : ℤ)) : H ≤ p - 1 := by
  have := higher_lt degree place positive higher surplus
  omega

/-- A code first chooses `H < p`. Each of the `H+k` marked slots has a
position and a type. Each of the `d` labeled derivatives chooses any position,
including a connection position. Different derivatives may hit the same input. -/
abbrev Slots (L : Type*) (p k d n : ℕ) :=
  Σ H : Fin p, (Fin (H.val + k) → Fin (n + H.val + k) × L) ×
    (Fin d → Fin (n + H.val + k))

/-- Degree of the polynomial counting slots and derivative assignments. -/
def exponent (p k d : ℕ) := p - 1 + k + d

/-- A uniform coefficient for the count, independent of the connection count `n`. -/
def constant (L : Type*) [Fintype L] (p k d : ℕ) :=
  p * ((1 + (p - 1 + k)) * (1 + Fintype.card L)) ^ exponent p k d

theorem slots_card (L : Type*) [Fintype L] (p k d n : ℕ) :
    Fintype.card (Slots L p k d n) =
      ∑ h : Fin p, ((n + h.val + k) * Fintype.card L) ^ (h.val + k) *
        (n + h.val + k) ^ d := by
  simp only [Slots, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]

/-- Allowing all positions independently gives a polynomial overcount of
the admissible words, uniform even at `n = 0`. -/
theorem slots_le (L : Type*) [Fintype L] (p k d n : ℕ) :
    Fintype.card (Slots L p k d n) ≤ constant L p k d * (1 + n) ^ exponent p k d := by
  let c := (1 + (p - 1 + k)) * (1 + Fintype.card L)
  rw [slots_card]
  calc
    _ ≤ ∑ _h : Fin p, (c * (1 + n)) ^ exponent p k d := by
      refine Finset.sum_le_sum fun h _ => ?_
      have len : n + h.val + k ≤ (1 + (p - 1 + k)) * (1 + n) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
        omega
      have marked : (n + h.val + k) * Fintype.card L ≤ c * (1 + n) := by
        rw [show c * (1 + n) = (1 + (p - 1 + k)) * (1 + n) * (1 + Fintype.card L) from
          Nat.mul_right_comm _ _ _]
        exact Nat.mul_le_mul len (by omega)
      have plain : n + h.val + k ≤ c * (1 + n) := by
        refine len.trans (Nat.mul_le_mul_right _ ?_)
        exact Nat.le_mul_of_pos_right _ (by omega)
      calc
        _ ≤ (c * (1 + n)) ^ (h.val + k) * (c * (1 + n)) ^ d :=
          Nat.mul_le_mul (Nat.pow_le_pow_left marked _) (Nat.pow_le_pow_left plain _)
        _ ≤ _ := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right (by unfold c; positivity)
          unfold exponent
          omega
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
        ← mul_assoc]
      rfl

/-- The count applies to any finite family with a faithful encoding by these data. -/
theorem card_le {ι : Type*} [Fintype L] (s : Finset ι) (encode : ↥s ↪ Slots L p k d n) :
    (s.card : ℝ) ≤ constant L p k d * (1 + (n : ℝ)) ^ exponent p k d := by
  have h := (Fintype.card_le_of_embedding encode).trans (slots_le L p k d n)
  rw [Fintype.card_coe] at h
  exact_mod_cast h

/-- A word records its higher inputs first and its `k` morphism inputs second
in the list of marks. The position in the word is the first component of
each mark. At every unmarked position there is a degree-one connection.
Consequently the sum over the marks is the surplus of the entire word. -/
structure Word (L : Type*) (formDegree : L → ℕ) (p k d n : ℕ) where
  higher : ℕ
  mark : Fin (higher + k) → Fin (n + higher + k) × L
  derivative : Fin d → Fin (n + higher + k)
  distinct : Function.Injective (fun i => (mark i).1)
  positive : ∀ i, 1 ≤ formDegree (mark i).2
  high : ∀ i : Fin higher, 2 ≤ formDegree (mark (Fin.castAdd k i)).2
  surplus : 1 + ∑ i, ((formDegree (mark i).2 : ℤ) - 1) = (p : ℤ)

namespace Word

variable {formDegree : L → ℕ}

/-- Exactly `n` positions are left for connections. -/
theorem connection_count (w : Word L formDegree p k d n) :
    (Finset.univ \ Finset.univ.map
      (⟨fun i => (w.mark i).1, w.distinct⟩ : Fin (w.higher + k) ↪ Fin (n + w.higher + k))).card = n := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_map,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  omega

theorem higher_lt (w : Word L formDegree p k d n) : w.higher < p :=
  WordCount.higher_lt (fun i => formDegree (w.mark i).2) (Fin.castAddEmb k)
    w.positive w.high w.surplus

theorem higher_le (w : Word L formDegree p k d n) : w.higher ≤ p - 1 := by
  have := w.higher_lt
  omega

/-- The code retains every choice in the word. Only the proofs are discarded. -/
def encode : Word L formDegree p k d n ↪ Slots L p k d n where
  toFun w := ⟨⟨w.higher, w.higher_lt⟩, w.mark, w.derivative⟩
  inj' := by
    rintro ⟨a, f, u, _, _, _, _⟩ ⟨b, g, v, _, _, _, _⟩ h
    have hab : a = b := congrArg (fun z : Slots L p k d n => z.1.val) h
    subst b
    have huv : (f, u) = (g, v) := eq_of_heq (Sigma.mk.inj h).2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv
    rfl

noncomputable instance [Fintype L] : Fintype (Word L formDegree p k d n) :=
  Fintype.ofInjective encode encode.injective

theorem card_le [Fintype L] (s : Finset (Word L formDegree p k d n)) :
    (s.card : ℝ) ≤ constant L p k d * (1 + (n : ℝ)) ^ exponent p k d :=
  WordCount.card_le s ⟨fun x => encode x.val, fun _ _ h => Subtype.ext (encode.injective h)⟩

end Word

end GlobalResolutions.NormalSeries.WordCount

namespace GlobalResolutions.NormalSeries.FactorialBound

open WordCount

/-- The termwise length estimate now suffices. Both the higher-input bound
and the polynomial count follow from the slot data and the surplus identity. -/
theorem of_slotted_words {X F L : Type*} [NormedAddCommGroup F] [Fintype L]
    {formDegree : L → ℕ} {p k d : ℕ} {K : Set X}
    (words : ∀ n, Finset (Word L formDegree p k d n))
    (term : ∀ n, Word L formDegree p k d n → X → F)
    (q : ℕ) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R)
    (bound : ∀ n w, w ∈ words n → ∀ x ∈ K,
      ‖term n w x‖ ≤ D * (1 + ((n + w.higher + k : ℕ) : ℝ)) ^ q *
        R ^ (n + w.higher + k) / (n + w.higher + k).factorial) :
    FactorialBound (fun n x => ∑ w ∈ words n, term n w x) K := by
  exact of_word_lengths words term (fun _ w => w.higher) k (p - 1) (exponent p k d) q
    (A := constant L p k d) (by positivity) hD hR
    (fun n => Word.card_le (words n)) (fun _ w _ => w.higher_le) bound

end GlobalResolutions.NormalSeries.FactorialBound
