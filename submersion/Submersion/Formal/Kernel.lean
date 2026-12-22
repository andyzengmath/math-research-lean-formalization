module

public import Submersion.Formal.Vanishing
public import Submersion.Formal.Faithful

/-!
# The uniform Taylor kernel is the extended base-flat ideal

The forward inclusion uses the parameterized division theorem
on a single product neighborhood. The other inclusion follows
from compatibility of the two Taylor homomorphisms.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Submersion.Formal

open Division

variable {d : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem base_ker (d : ℕ) : RingHom.ker (germ (𝓝 (0 : Coord d))) ≤ RingHom.ker (base d) := by
  intro f h
  rw [RingHom.mem_ker] at h ⊢
  rw [← map_zero (germ _)] at h
  exact (base_near (germ_eq.mp h)).trans (map_zero _)

def baseMap (d : ℕ) : Base d →+* Series d :=
  RingHom.liftOfSurjective _ (germ_surjective _) ⟨base d, base_ker d⟩

theorem baseMap_germ (f : Smooth (Coord d)) : baseMap d (germ _ f) = base d f :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

def jointRaw (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Smooth (Coord d × P) →+* Uniform (Fin d) P :=
  ((Germ.coeRingHom (𝓝 0)).comp (joint d P)).codRestrict (uniformRing _ _)
    fun F ↦ ⟨univ, univ_mem, _, joint_regular F univ, rfl⟩

theorem jointRaw_eq {F G : Smooth (Coord d × P)} :
    jointRaw d P F = jointRaw d P G ↔ joint d P F =ᶠ[𝓝 0] joint d P G :=
  Subtype.ext_iff.trans Germ.coe_eq

theorem joint_ker (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    RingHom.ker (germ (𝓝 (0 : Coord d × P))) ≤ RingHom.ker (jointRaw d P) := by
  intro F h
  rw [RingHom.mem_ker] at h ⊢
  rw [← map_zero (germ _)] at h
  exact (jointRaw_eq.mpr (joint_near (germ_eq.mp h))).trans (map_zero _)

def jointMap (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Joint d P →+* Uniform (Fin d) P :=
  RingHom.liftOfSurjective _ (germ_surjective _) ⟨jointRaw d P, joint_ker d P⟩

theorem jointMap_germ (F : Smooth (Coord d × P)) :
    jointMap d P (germ _ F) = jointRaw d P F :=
  RingHom.liftOfSurjective_comp_apply _ _ _ _

theorem compatible (f : Base d) :
    jointMap d P (pointProjection _ P f) = constant (Fin d) P (baseMap d f) := by
  obtain ⟨f, rfl⟩ := germ_surjective _ f
  change jointMap d P (germ _ (projection _ _ f)) = _
  rw [jointMap_germ, baseMap_germ]
  apply Subtype.ext
  exact Germ.coe_eq.mpr (Eventually.of_forall (joint_projection P f))

def flatIdeal (d : ℕ) : Ideal (Base d) := RingHom.ker (baseMap d)

def extended (d : ℕ) (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Ideal (Joint d P) := (flatIdeal d).map (pointProjection _ _)

theorem mem_flatIdeal (f : Smooth (Coord d)) :
    germ (𝓝 0) f ∈ flatIdeal d ↔ FlatAlong {0} f.val := by
  rw [flatIdeal, RingHom.mem_ker, baseMap_germ, base_zero_iff]

theorem extended_le : extended d P ≤ RingHom.ker (jointMap d P) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro f h
  change jointMap d P (pointProjection _ _ f) = 0
  rw [compatible, show baseMap d f = 0 from h, map_zero]

theorem jointMap_zero (F : Smooth (Coord d × P)) :
    jointMap d P (germ _ F) = 0 ↔ ∀ᶠ y in 𝓝 (0:P), joint d P F y = 0 := by
  rw [jointMap_germ, ← map_zero (jointRaw _ _), jointRaw_eq, map_zero]
  rfl

variable [FiniteDimensional ℝ P]

theorem uniform_kernel : RingHom.ker (jointMap d P) = extended d P := by
  refine le_antisymm ?_ extended_le
  intro u hu
  obtain ⟨F, rfl⟩ := germ_surjective _ u
  obtain ⟨V, sub, op, m⟩ := mem_nhds_iff.mp ((jointMap_zero F).mp hu)
  have flat := (joint_zero_iff op).mp (show ∀ y ∈ V, joint d P F y = 0 from fun _ hy ↦ sub hy)
  obtain ⟨r, G, sr, _, _, fr, sg, _, U, hU, W, hW, _, _, eq⟩ :=
    product_neighborhood univ_mem (op.mem_nhds m) (smooth F).contDiffOn flat
  let a : Smooth (Coord d) := ⟨r, sr⟩
  let g : Smooth (Coord d × P) := ⟨G, sg⟩
  have val : germ (𝓝 0) F = germ _ (projection _ _ a * g) := by
    apply germ_eq.mpr
    exact mem_nhds_prod_iff.mpr ⟨U, hU, W, hW, fun z hz ↦ eq _ hz.1 _ hz.2⟩
  rw [val, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (pointProjection _ P)
    ((mem_flatIdeal a).mpr fr))

theorem mem_extended (F : Smooth (Coord d × P)) :
    germ (𝓝 0) F ∈ extended d P ↔
      ∃ V ∈ 𝓝 (0:P), FlatAlong ((univ ×ˢ V) ∩ Division.over P {0}) F.val := by
  rw [← uniform_kernel, RingHom.mem_ker, jointMap_zero]
  constructor
  · intro h
    obtain ⟨V, sub, op, m⟩ := mem_nhds_iff.mp h
    exact ⟨V, op.mem_nhds m, (joint_zero_iff op).mp fun _ hy ↦ sub hy⟩
  · rintro ⟨V, hv, flat⟩
    filter_upwards [hv] with y hy
    exact taylor_zero (flat (0,y) ⟨⟨mem_univ _, hy⟩, mem_singleton _⟩)

end Submersion.Formal
