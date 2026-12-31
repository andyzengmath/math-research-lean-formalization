module

public import GlobalResolutions.InsertedScale
public import GlobalResolutions.InsertedLetters
public import GlobalResolutions.InsertedValues
public import GlobalResolutions.DifferentiatedLetter
public import GlobalResolutions.MergedWord

@[expose] public section

/-!
# The scalar integrals of the two changed lists

The selected fields keep their ordinary degrees on the ambient simplex.
Packing a degree with its field removes the equality casts in the
indexed definitions.
-/

open GlobalResolutions.Kernel.Twist GlobalResolutions.Kernel.TimeShuffle

noncomputable section

namespace GlobalResolutions.Kernel.Bar.Inserted

open FunctionWord

variable {N n d : ℕ} {E A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Choose the component at the assigned ordinary degree. -/
abbrev chosen (b : Letter E A d) : Form E A (d + 1) b.2.1.val :=
  b.2.2 b.2.1

/-- The derivative at a specified occurrence in the word. -/
def raisedValue (v : Fin N → Letter E A d) (i : Fin N) (h : (v i).2.1.val + 1 ≤ d + 1)
    (x : E) : A :=
  scalar ((List.ofFn v).take i.val ++ raiseLetter (v i) h :: (List.ofFn v).drop (i.val + 1)) x

/-- Removing the local forms-first sign leaves the ordinary ordered wedge. -/
def mergedValue (v : Fin N → Letter E A d) (i : Fin (N - 1))
    (h : (v (first i)).2.1.val + (v (second i)).2.1.val ≤ d + 1) (x : E) : A :=
  let b := v (first i)
  let c := v (second i)
  (-1 : ℝ) ^ ((b.1 - b.2.1.val) * c.2.1.val) •
    scalar ((List.ofFn v).take i.val ++ joinLetter b c h :: (List.ofFn v).drop (i.val + 2)) x

private theorem of_selected {q : Fin N → ℕ} (v : Fin N → Letter E A d)
    (g : ∀ i, Form E A (d + 1) (q i)) (x : E)
    (h : ∀ i, (⟨(v i).2.1.val, chosen (v i)⟩ : Σ k, Form E A (d + 1) k) = ⟨q i, g i⟩) :
    scalar (List.ofFn v) x = Raw.wordIntegral g x := by
  rw [scalar_ofFn]
  exact congrArg (fun u : Fin N → Σ k, Form E A (d + 1) k =>
    Raw.wordIntegral (q := fun i => (u i).1) (fun i => (u i).2) x) (funext h)

private theorem pack_cast {a b : ℕ} (h : a = b) (g : Raw.Coefficient E A d a) :
    (⟨b, cast (congrArg (Raw.Coefficient E A d) h) g⟩ : Σ k, Form E A (d + 1) k) =
      ⟨a, g⟩ := by
  subst b
  rfl

theorem raisedValue_eq (v : Fin (n + 1) → Letter E A d) (i : Fin (n + 1))
    (h : (v i).2.1.val + 1 ≤ d + 1) (x : E) :
    raisedValue v i h x =
      Raw.wordIntegral (Raw.differentiated (q := fun j => (v j).2.1.val)
        (fun j => chosen (v j)) i) x := by
  let u (j : Fin (n + 1)) := if j = i then raiseLetter (v i) h else v j
  have hu := Raw.Edge.replace_list v u i (fun j hj => ite_eq_right hj)
  rw [show u i = raiseLetter (v i) h from ite_eq_left rfl] at hu
  rw [raisedValue, ← show List.ofFn u =
    (List.ofFn v).take i.val ++ raiseLetter (v i) h :: (List.ofFn v).drop (i.val + 1) from hu]
  apply of_selected
  intro j
  by_cases hj : j = i
  · subst j
    rw [show u i = raiseLetter (v i) h from ite_eq_left rfl, Raw.differentiated, dite_eq_left rfl,
      pack_cast (Raw.raised_self _ i).symm]
    exact congrArg (Sigma.mk ((v i).2.1.val + 1))
      (differentialPiece_degree (v i).2.2 (v i).2.1 h)
  · rw [show u j = v j from ite_eq_right hj, Raw.differentiated, dite_eq_right hj,
      pack_cast (Raw.raised_ne _ hj).symm]

private theorem pack_smul {a b : ℕ} (h : a = b) (c : ℝ) (g : Raw.Coefficient E A d a) :
    (⟨b, c • cast (congrArg (Raw.Coefficient E A d) h) g⟩ : Σ k, Form E A (d + 1) k) =
      ⟨a, c • g⟩ := by
  subst b
  rfl

theorem mergedValue_eq (v : Fin (n + 1) → Letter E A d) (i : Fin n)
    (h : (v i.castSucc).2.1.val + (v i.succ).2.1.val ≤ d + 1) (x : E) :
    mergedValue v i h x =
      Raw.wordIntegral (Raw.mergedWord (q := fun j => (v j).2.1.val)
        (fun j => chosen (v j)) i) x := by
  let u (j : Fin n) := if j = i then joinLetter (v i.castSucc) (v i.succ) h
    else v (i.succ.succAbove j)
  let c := (-1 : ℝ) ^ (((v i.castSucc).1 - (v i.castSucc).2.1.val) * (v i.succ).2.1.val)
  let f := Raw.mergedWord (q := fun j => (v j).2.1.val) (fun j => chosen (v j)) i
  have hu := Raw.Edge.merged_list v u i (fun j hj => ite_eq_right hj)
  rw [show u i = joinLetter (v i.castSucc) (v i.succ) h from ite_eq_left rfl] at hu
  change c • scalar (Raw.Edge.before v i.castSucc ++
    joinLetter (v i.castSucc) (v i.succ) h :: Raw.Edge.after v i.succ) x = _
  rw [← hu]
  have hs : c * c = 1 := by
    rw [← mul_zpow]
    simp
  trans c • Raw.wordIntegral (fun j => (if j = i then c else 1) • f j) x
  · apply congrArg
    apply of_selected
    intro j
    by_cases hj : j = i
    · subst j
      rw [show u i = joinLetter (v i.castSucc) (v i.succ) h from ite_eq_left rfl]
      simp only [ite_true, f, Raw.mergedWord, dite_true]
      rw [pack_smul (Raw.mergedDegree_self _ i).symm]
      exact congrArg (Sigma.mk ((v i.castSucc).2.1.val + (v i.succ).2.1.val))
        (productPiece_degree (v i.castSucc).1 (v i.castSucc).2.2 (v i.succ).2.2
          ((v i.castSucc).2.1, (v i.succ).2.1) h)
    · rw [show u j = v (i.succ.succAbove j) from ite_eq_right hj]
      simp only [hj, ite_false, one_smul, f, Raw.mergedWord, dite_false]
      rw [pack_cast (Raw.mergedDegree_ne _ hj).symm]
  · rw [Raw.wordIntegral_smul_slot, smul_smul, hs, one_smul]

end GlobalResolutions.Kernel.Bar.Inserted
