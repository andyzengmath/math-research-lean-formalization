module

public import Submersion.Interval.Windows.Packing

/-!
# Two banks on the locus of nonzero finite jets

One chart on each component of the complement supplies the first bank.
The second uses the disjoint balls from the maximal family. This gives
the full pointwise decay estimate up to the edge of the working box.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Interval.Windows

open Assembly
open scoped Classical

def center (S : Set ℝ) := if h : S.Nonempty then h.some else 0

theorem center_mem {S : Set ℝ} (ne : S.Nonempty) : center S ∈ S := by
  rw [center, dite_eq_left ne]
  exact ne.some_mem

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n d j M : ℕ} {X : ℝ → Rows H d} {σ : ℝ → ℝ} {T : Set ℝ} {A W : ℝ}

theorem component_field (g : Gauge σ) (a : 0 ≤ A) (atlas : Atlas X j M n A σ)
    (sep : Collars (active σ) T σ)
    (cover : ∀ x ∈ active σ, ∃ z ∈ T, dist x z ≤ 3*σ x) :
    ∃ F : ℝ → Pair H d n, ∀ x ∈ active σ \ T,
      Good X F x ∧ Control j M (A*2^M) (σ x) F x := by
  let U := active σ \ T
  let c x := center (connectedComponentIn U x)
  choose! F chart using atlas
  let F₀ (x : ℝ) := F (c x) x
  refine ⟨F₀, ?_⟩
  intro x hx
  have left := mem_connectedComponentIn (show x ∈ U from hx)
  have right : c x ∈ connectedComponentIn U x := center_mem ⟨x, left⟩
  have mem := connectedComponentIn_subset U x right
  have convex : (connectedComponentIn U x).OrdConnected :=
    isPreconnected_connectedComponentIn.ordConnected
  have forward := g.short cover ((convex.uIcc_subset left right).trans
    (connectedComponentIn_subset U x))
  have backward := g.short cover ((convex.uIcc_subset right left).trans
    (connectedComponentIn_subset U x))
  have ins : dist x (c x) < 16*σ (c x) := by
    rw [dist_comm]
    linarith only [backward, mem.1.2]
  obtain ⟨u, v⟩ := chart _ mem.1 x ins
  have eq : F₀ =ᶠ[𝓝 x] F (c x) := by
    filter_upwards [sep.op.connectedComponentIn.eventually_mem left] with y hy
    have e : c x = c y := congrArg center (connectedComponentIn_eq hy)
    exact congrArg (fun t ↦ F t y) e.symm
  exact ⟨u.congr eq, (v.adjust a mem.1.2.le hx.1.2.le (by norm_num : (1:ℝ) ≤ 2)
    (g.comparable hx.1.1 mem.1.1 forward)).congr eq⟩

def ordinaryCost (j M : ℕ) (W A : ℝ) := cost j W (A*2^M*2^M) * 2^M

theorem ordinary_ge (p : Profiles j W) (a : 0 ≤ A) (M : ℕ) :
    A*2^M ≤ ordinaryCost j M W A := by
  have two := one_le_pow₀ (n := M) (by norm_num : (1:ℝ) ≤ 2)
  have l := le_mul_of_one_le_right (by positivity : 0 ≤ A*2^M) two
  have e := l.trans (p.ge (by positivity))
  exact e.trans (le_mul_of_one_le_right ((by positivity : 0 ≤ A*2^M).trans e) two)

theorem ordinary (p : Profiles j W) (le : j ≤ M) (g : Gauge σ)
    (a : 0 ≤ A) (atlas : Atlas X j M n A σ) :
    ∃ F : ℝ → Pair H d (n+n), ∀ x ∈ active σ,
      Good X F x ∧ Control j M (ordinaryCost j M W A) (σ x) F x := by
  obtain ⟨T, sep, cover⟩ := g.packing
  obtain ⟨F, hf⟩ := component_field g a atlas sep cover
  choose! G chart using atlas
  refine ⟨paste T σ F G, ?_⟩
  intro x hx
  by_cases h : ∃ z ∈ T, dist x z < σ z
  · obtain ⟨z, hz, near⟩ := h
    have mem := sep.sub hz
    have q := mem.2
    have xz : σ x ≤ 2*σ z :=
      g.comparable mem.1 hx.1 (by rw [dist_comm]; linarith)
    have zx : σ z ≤ 2*σ x := by linarith only [g.lip _ hx.1 _ mem.1, near, q]
    have two := one_le_pow₀ (n := M) (by norm_num : (1:ℝ) ≤ 2)
    have ak : A ≤ A*2^M*2^M :=
      (le_mul_of_one_le_right a two).trans (le_mul_of_one_le_right (by positivity) two)
    obtain ⟨good, b⟩ := chart z mem x (by linarith only [near, q])
    have prior (ne : x ≠ z) : Good X F x ∧ Control j M (A*2^M*2^M) (σ z) F x := by
      obtain ⟨s, est⟩ := hf x ⟨hx, sep.off_center hz near ne⟩
      exact ⟨s, est.adjust (by positivity) hx.2.le q.le (by norm_num : (1:ℝ) ≤ 2) xz⟩
    obtain ⟨u, v⟩ := sep.local_data p le (a.trans ak) hz near
      (G := G) ⟨good, b.weaken q.le ak⟩ prior
    exact ⟨u, v.adjust ((a.trans ak).trans (p.ge (a.trans ak))) q.le hx.2.le
      (by norm_num : (1:ℝ) ≤ 2) zx⟩
  · obtain ⟨u, v⟩ := sep.outside_data G (by positivity : 0 ≤ A*2^M)
      hx h hx.2.le (hf x (sep.off hx h))
    exact ⟨u, v.weaken hx.2.le (ordinary_ge p a M)⟩

end Submersion.Interval.Windows
