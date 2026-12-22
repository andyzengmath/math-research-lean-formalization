module

public import GlobalResolutions.AffineHornProjection

@[expose] public section

/-!
# Horn maps for the ordered Duskin nerve

On every included face and every intersection, the distinguished
vertex witnesses nonemptiness. Thus extension of ordered data to all
orientations gives an equivalence of the actual matching spaces.
-/

open scoped ContDiff

noncomputable section

namespace GlobalResolutions.Affine

open RootData

variable {V : Type*} [LinearOrder V] {r : V}

def facet (d : Other r) : Other d.1 →o V where
  toFun := Subtype.val
  monotone' _ _ h := h

def overlapLeft (d e : Other r) : Overlap d e →o Other d.1 where
  toFun i := ⟨i.1, i.2.1⟩
  monotone' _ _ h := h

def overlapRight (d e : Other r) : Overlap d e →o Other e.1 where
  toFun i := ⟨i.1, i.2.2⟩
  monotone' _ _ h := h

@[ext] structure DuskinHorn {V : Type*} [LinearOrder V] (r : V) where
  face : ∀ d : Other r, Duskin (Other d.1)
  agree : ∀ d e, (face d).pull (overlapLeft d e) = (face e).pull (overlapRight d e)

def Duskin.horn (r : V) (S : Duskin V) : DuskinHorn r where
  face d := S.pull (facet d)
  agree _ _ := rfl

def Horn.ordered (H : Horn r) : DuskinHorn r where
  face d := (H.face d).ordered
  agree d e := congrArg Nerve.ordered (H.agree d e)

theorem ordered_horn (S : Nerve V) (r : V) :
    (S.horn r).ordered = S.ordered.horn r := rfl

variable [Fintype V]

theorem Nerve.ordered_bijective [Nonempty V] :
    Function.Bijective (Nerve.ordered (V := V)) := by
  let _ := Fintype.toOrderBot V
  exact Duskin.equivNerve.symm.bijective

theorem Horn.ordered_bijective : Function.Bijective (Horn.ordered (r := r)) := by
  constructor
  · intro H K e
    apply Horn.ext
    funext d
    let _ : Nonempty (Other d.1) := ⟨Horn.rootIn d⟩
    exact Nerve.ordered_bijective.1 (congrArg (fun D => D.face d) e)
  · intro H
    have cover (d : Other r) : ∃ S : Nerve (Other d.1), S.ordered = H.face d := by
      let _ : Nonempty (Other d.1) := ⟨Horn.rootIn d⟩
      exact Nerve.ordered_bijective.2 _
    choose F hF using cover
    have compatible (d e : Other r) :
        (F d).pull (overlapLeft d e) = (F e).pull (overlapRight d e) := by
      let _ : Nonempty (Overlap d e) := ⟨⟨r, d.2.symm, e.2.symm⟩⟩
      apply Nerve.ordered_bijective.1
      rw [Duskin.ordered_pull, Duskin.ordered_pull, hF, hF, H.agree d e]
    exact ⟨⟨F, compatible⟩, DuskinHorn.ext (funext hF)⟩

def Horn.orderedEquiv (r : V) : Horn r ≃ DuskinHorn r :=
  Equiv.ofBijective _ Horn.ordered_bijective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def DuskinHorn.Smooth (H : E → DuskinHorn r) : Prop :=
  ∀ d, Duskin.Smooth (fun t => (H t).face d)

theorem Nerve.smooth_iff_ordered [Nonempty V] (S : E → Nerve V) :
    Nerve.Smooth S ↔ Duskin.Smooth (fun t => (S t).ordered) := by
  let _ := Fintype.toOrderBot V
  change Nerve.Smooth S ↔ Duskin.Smooth (fun t => Duskin.equivNerve.symm (S t))
  rw [Duskin.smooth_iff_extend]
  simp only [Equiv.apply_symm_apply]

theorem Horn.smooth_iff_ordered (H : E → Horn r) :
    Horn.Smooth H ↔ DuskinHorn.Smooth (fun t => (H t).ordered) := by
  apply forall_congr'
  intro d
  let _ : Nonempty (Other d.1) := ⟨rootIn d⟩
  exact Nerve.smooth_iff_ordered _

def DuskinHorn.chart (d₀ : Other r) : DuskinHorn r ≃ Horn.Space r :=
  (Horn.orderedEquiv r).symm.trans (Horn.chart d₀)

theorem DuskinHorn.smooth_iff_chart (d₀ : Other r) (H : E → DuskinHorn r) :
    Smooth H ↔ ContDiff ℝ ∞ (fun t => chart d₀ (H t)) := by
  let K := fun t => (Horn.orderedEquiv r).symm (H t)
  have eq : (fun t => (K t).ordered) = H := funext fun t => (Horn.orderedEquiv r).apply_symm_apply _
  have e := Horn.smooth_iff_ordered K
  rw [eq] at e
  exact e.symm.trans (Horn.smooth_iff_chart K d₀)

namespace Duskin

def chart [OrderBot V] (r : V) : Duskin V ≃ Coordinates r :=
  equivNerve.trans (Nerve.chart r)

theorem smooth_iff_chart [OrderBot V] (r : V) (S : E → Duskin V) :
    Smooth S ↔ ContDiff ℝ ∞ (fun t => chart r (S t)) :=
  (smooth_iff_extend S).trans (Nerve.smooth_iff_chart _ r)

theorem horn_projection [OrderBot V] (d₀ : Other r) :
    DuskinHorn.chart d₀ ∘ horn r ∘ (chart r).symm =
      Horn.chart d₀ ∘ Nerve.horn r ∘ (Nerve.chart r).symm := by
  funext x
  let S := (Nerve.chart r).symm x
  change Horn.chart d₀ ((Horn.orderedEquiv r).symm (Horn.orderedEquiv r (S.horn r))) =
    Horn.chart d₀ (S.horn r)
  rw [Equiv.symm_apply_apply]

/-- The ordered horn map is globally a split projection between smooth
coordinate spaces. Both smooth structures are detected on the original data. -/
theorem horn_submersion {n : ℕ} (r : Fin (n + 2)) :
    Function.Surjective (horn r) ∧
      ∃ (P : Coordinates r →L[ℝ] Horn.Space r) (J : Horn.Space r →L[ℝ] Coordinates r),
        Function.RightInverse J P ∧
        ∀ x, HasFDerivAt (DuskinHorn.chart (Horn.firstFace r) ∘ horn r ∘
          (chart r).symm) P x := by
  constructor
  · intro D
    obtain ⟨H, rfl⟩ := Horn.ordered_bijective.2 D
    obtain ⟨S, rfl⟩ := Horn.surjective (Horn.firstFace r) H
    exact ⟨S.ordered, rfl⟩
  · rw [horn_projection]
    exact Horn.split_derivative _

theorem smooth_filler {n : ℕ} {r : Fin (n + 2)}
    (H : E → DuskinHorn r) (hH : DuskinHorn.Smooth H) :
    ∃ S : E → Duskin (Fin (n + 2)), Smooth S ∧ ∀ t, (S t).horn r = H t := by
  let K := fun t => (Horn.orderedEquiv r).symm (H t)
  have eq : (fun t => (K t).ordered) = H := funext fun t => (Horn.orderedEquiv r).apply_symm_apply _
  have hK : Horn.Smooth K := (Horn.smooth_iff_ordered K).mpr (eq.symm ▸ hH)
  obtain ⟨S, hs, he⟩ := smooth_horn_filler K hK
  refine ⟨fun t => (S t).ordered, (Nerve.smooth_iff_ordered S).mp hs, fun t => ?_⟩
  rw [← ordered_horn, he]
  exact congrFun eq t

theorem higher_horn_unique {n : ℕ} {r : Fin (n + 4)} (H : DuskinHorn r) :
    ∃! S : Duskin (Fin (n + 4)), S.horn r = H := by
  obtain ⟨S, hs⟩ := (horn_submersion r).1 H
  refine ⟨S, hs, fun T ht => ?_⟩
  obtain ⟨A, rfl⟩ := Nerve.ordered_bijective.2 S
  obtain ⟨B, rfl⟩ := Nerve.ordered_bijective.2 T
  rw [← ordered_horn] at hs ht
  exact congrArg Nerve.ordered (Horn.injective (Horn.firstFace r) (by simp)
    (Horn.ordered_bijective.1 (ht.trans hs.symm)))

end Duskin
end GlobalResolutions.Affine
