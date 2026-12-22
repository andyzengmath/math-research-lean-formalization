module

public import GlobalResolutions.TwistReading
public import GlobalResolutions.FormSeries

@[expose] public section

/-!
# Selecting the codes of an expansion

Take the finite set of codes occurring at each connection count. Injectivity
retains the multiplicity of equal summands and makes the connection label and
the phase single valued on the selected codes.
-/

open scoped Classical

noncomputable section

namespace GlobalResolutions.Kernel.Twist

/-- The full history type `H` indexes the individual homogeneous terms. -/
structure WordFamily (H I : Type*) (special : I → Bool) (d k : ℕ) where
  word : H → MarkedWord I special d k
  faithful : Function.Injective (fun h => (word h).encode)
  sign : H → ℕ

namespace WordFamily

variable {H I : Type*} {special : I → Bool} {d k : ℕ}
    (F : WordFamily H I special d k)

/-- Use arbitrary values outside the selected codes and outside each
word. Only the names of the unmarked positions enter the integral. -/
def lookup (fallback : I) : Codes I d k → ℕ → I :=
  Function.extend (fun h => (F.word h).encode)
    (fun h i => if hi : i < (F.word h).length then ((F.word h).slot ⟨i, hi⟩).1 else fallback)
    (fun _ _ => fallback)

variable [Finite I] (fallback : I)

def series : FormSeries I (Component I d) degree d k 0 :=
  let _ := Fintype.ofFinite I
  { words := fun n =>
      Finset.univ.filter fun w => ⟨n, w⟩ ∈ Set.range (fun h => (F.word h).encode)
    connection := fun n w i => F.lookup fallback ⟨n, w⟩ i.val
    phase := fun n w => Function.extend (fun h => (F.word h).encode) F.sign (fun _ => 0) ⟨n, w⟩ }

theorem mem_words (n : ℕ) (w : Code I d k n) :
    w ∈ (F.series fallback).words n ↔ ∃ h, (F.word h).encode = ⟨n, w⟩ := by
  simp only [series, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]

theorem connection_eq (h : H) :
    (F.series fallback).connection (F.word h).connections (F.word h).code =
      (F.word h).connection := by
  funext i
  change F.lookup fallback (F.word h).encode i.val = _
  unfold lookup
  rw [F.faithful.extend_apply]
  rw [dite_eq_left (show i.val < (F.word h).length from
    (Fin.cast (F.word h).length_eq i).isLt)]
  rfl

theorem phase_eq (h : H) :
    (F.series fallback).phase (F.word h).connections (F.word h).code = F.sign h :=
  F.faithful.extend_apply F.sign (fun _ => 0) h

/-- Read the two indices used by the integral estimate as a single history. -/
def equiv : H ≃ Σ n, ↥((F.series fallback).words n) := by
  let selected := fun h : H =>
    (⟨(F.word h).connections, (F.word h).code, (F.mem_words fallback _ _).mpr ⟨h, rfl⟩⟩ :
      Σ n, ↥((F.series fallback).words n))
  refine Equiv.ofBijective selected ⟨?_, ?_⟩
  · intro a b he
    exact F.faithful (congrArg (fun y : Σ n, ↥((F.series fallback).words n) =>
      (⟨y.1, y.2.val⟩ : Codes I d k)) he)
  · rintro ⟨n, w, hw⟩
    obtain ⟨h, he⟩ := (F.mem_words fallback _ _).mp hw
    refine ⟨h, ?_⟩
    unfold MarkedWord.encode at he
    cases he
    rfl

theorem equiv_count (h : H) :
    (F.equiv fallback h).1 = (F.word h).connections := rfl

end WordFamily

end GlobalResolutions.Kernel.Twist
