module

public import GlobalResolutions.BarFaces
public import GlobalResolutions.OrderedSlice
public import GlobalResolutions.StokesAxes

@[expose] public section

/-!
# Affine face parameters for the time simplex and height cube

Use the omitted-vertex maps for the times and insertion of a constant for
the heights. The derivatives act on the axes in the source of each map.
-/

open Set

noncomputable section

namespace GlobalResolutions.Kernel.Stokes

variable {N n d m : ℕ}

/-- Parametrize an endpoint or a collision by the smaller time simplex. -/
def timeFace (d : ℕ) (k : Fin (n + 2)) (w : Times n × Times d) :
    Times (n + 1) × Times d :=
  ((Bar.Face.omitVertex k).map w.1, w.2)

/-- The height coordinates are unchanged on a time face. -/
def timeTangent (d : ℕ) (k : Fin (n + 2)) :
    Times n × Times d →L[ℝ] Times (n + 1) × Times d :=
  (Bar.Face.omitVertex k).linear.prodMap (ContinuousLinearMap.id ℝ _)

theorem timeFace_affine (k : Fin (n + 2)) (w : Times n × Times d) :
    timeFace d k w = timeFace d k 0 + timeTangent d k w := by
  apply Prod.ext
  · change (Bar.Face.omitVertex k).map w.1 =
      (Bar.Face.omitVertex k).map 0 + (Bar.Face.omitVertex k).linear w.1
    rw [Bar.Face.map_eq_linear_add, Bar.Face.map_eq_linear_add,
      map_zero (Bar.Face.omitVertex k).linear, zero_add]
    exact add_comm _ _
  · exact (zero_add w.2).symm

theorem mapsTo_timeFace (d : ℕ) (k : Fin (n + 2)) :
    MapsTo (timeFace d k) (domain n d) (domain (n + 1) d) :=
  fun _ hw => ⟨(Bar.Face.omitVertex k).mapsTo_ordered hw.1, hw.2⟩

/-- Insert a fixed height, retaining all the times. -/
def heightFace (N : ℕ) (j : Fin (m + 1)) (c : ℝ) (w : Times N × Times m) :
    Times N × Times (m + 1) :=
  (w.1, j.insertNth c w.2)

/-- The derivative inserts zero at the fixed height. -/
def heightTangent (N : ℕ) (j : Fin (m + 1)) :
    Times N × Times m →L[ℝ] Times N × Times (m + 1) :=
  (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.pi
    (j.insertNth 0 (fun k => (ContinuousLinearMap.proj k : Times m →L[ℝ] ℝ))))

theorem heightTangent_apply (j : Fin (m + 1)) (w : Times N × Times m) :
    heightTangent N j w = (w.1, j.insertNth 0 w.2) := by
  refine Prod.ext rfl ?_
  change ContinuousLinearMap.pi
    (j.insertNth 0 (fun k => (ContinuousLinearMap.proj k : Times m →L[ℝ] ℝ))) w.2 =
      (j.insertNth 0 w.2 : Times (m + 1))
  funext b
  rcases j.eq_self_or_eq_succAbove b with rfl | ⟨a, rfl⟩
  · rw [ContinuousLinearMap.pi_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    rfl
  · rw [ContinuousLinearMap.pi_apply, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    rfl

theorem heightFace_affine (j : Fin (m + 1)) (c : ℝ) (w : Times N × Times m) :
    heightFace N j c w = heightFace N j c 0 + heightTangent N j w := by
  rw [heightTangent_apply]
  refine Prod.ext (zero_add w.1).symm ?_
  funext b
  rcases j.eq_self_or_eq_succAbove b with rfl | ⟨a, rfl⟩ <;> simp [heightFace]

theorem mapsTo_heightFace (N : ℕ) (j : Fin (m + 1)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    MapsTo (heightFace N j c) (domain N m) (domain N (m + 1)) :=
  fun _ hw => ⟨hw.1, OrderedSlice.insertNth_mem_cube j hc hw.2⟩

private theorem insert_zero_single (j : Fin (m + 1)) (b : Fin m) :
    (j.insertNth 0 (Pi.single b 1 : Times m) : Times (m + 1)) =
      Pi.single (j.succAbove b) 1 := by
  funext k
  rcases j.eq_self_or_eq_succAbove k with rfl | ⟨a, rfl⟩
  · rw [Fin.insertNth_apply_same, Pi.single_eq_of_ne (Fin.ne_succAbove _ b)]
  · simp only [Fin.insertNth_apply_succAbove, Pi.single_apply,
      j.succAbove_right_injective.eq_iff]

/-- Omitting a height gives the image of the ordered basis of its face. -/
theorem heightTangent_axes (N : ℕ) (j : Fin (m + 1)) :
    heightTangent N j ∘ axes N m = omitHeight N j := by
  funext k
  obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective k
  · rw [finSumFinEquiv_apply_left, Function.comp_apply, axes_time, omitHeight_left,
      heightTangent_apply]
    refine Prod.ext rfl ?_
    funext q
    rcases j.eq_self_or_eq_succAbove q with rfl | ⟨b, rfl⟩ <;> simp
  · rw [finSumFinEquiv_apply_right, Function.comp_apply, axes_height, omitHeight_right,
      heightTangent_apply]
    exact Prod.ext rfl (insert_zero_single j b)

end GlobalResolutions.Kernel.Stokes
