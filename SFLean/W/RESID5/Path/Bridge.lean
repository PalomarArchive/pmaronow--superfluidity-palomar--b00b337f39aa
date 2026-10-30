module

public import SFLean.Full.Contrib.RESID5.PathKernel
public import SFLean.W.AFD09.FieldWeight
public import SFLean.W.PATH024.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID5.Path
open SFLean.Full.Contrib SFLean.Full.Contrib.RESID319
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Sandwich

theorem uncoloured_coefficient (J : ℕ) (i : Fin J) :
    SUPT.colorCoefficients (uncoloured J) i = 1 := rfl

theorem uncoloured_gap (q : SUPT.Job) (J : ℕ) :
    sectorGap (labelledGeometry q J) (uncoloured J) = 0 := by
  simp [sectorGap, uncoloured]

theorem uncoloured_mixedPaths (J : ℕ) (t : Duration) (X Y : Start J)
    (ω : Direction J → Noise) :
    SUPT.mixedPaths J t (SUPT.colorCoefficients (uncoloured J)) X Y ω =
      euclideanPaths J t X Y ω := by
  ext s i c
  change X i c + s.val * (Y i c - X i c) +
    Real.sqrt (2 * t.val * SUPT.colorCoefficients (uncoloured J) i) *
      SFLean.Full.Challenge.V2.Stiffness.Paths.bridge (ω (i,c)) s = _
  rw [uncoloured_coefficient, mul_one]
  rfl

theorem uncoloured_mixedEuclideanBridge (J : ℕ) (t : Duration) (X Y : Start J) :
    SUPT.mixedEuclideanBridge J t (SUPT.colorCoefficients (uncoloured J))
      (SUPT.colorCoefficients_pos (uncoloured J)) X Y = euclideanBridge J t X Y := by
  unfold SUPT.mixedEuclideanBridge euclideanBridge endpointWeight normalizedEuclideanBridge
  simp only [uncoloured_coefficient, mul_one]
  congr 2
  funext ω
  exact uncoloured_mixedPaths J t X Y ω

theorem native_timeLaw_eq : Thermal.Slab.timeLaw = SUPT.unitTimeLaw := by
  rw [AFD09.timeLaw_eq_real]
  rfl

theorem field_on_representative (L : Length) (J : ℕ) (W : R3 → ℝ)
    (hW : ∀ x (v : Fin 3 → ℤ), W (x + L.val • integerVector v) = W x)
    (X : Start J) (i : Fin J) :
    W (representative J L (projectConfiguration J L X) i) = W (X i) := by
  have hs : ∀ c, ∃ z : ℤ,
      representative J L (projectConfiguration J L X) i c = X i c + L.val * (z : ℝ) := by
    intro c
    have he := congrFun (congrFun (PATH024.project_representative J L
      (projectConfiguration J L X)) i) c
    have hz : ((representative J L (projectConfiguration J L X) i c - X i c : ℝ) :
        AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr he
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff L.val).mp hz
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul] at hz
    linarith
  choose z hz using hs
  have hr : representative J L (projectConfiguration J L X) i =
      X i + L.val • integerVector z := by
    ext c
    change representative J L (projectConfiguration J L X) i c = X i c + L.val * (z c : ℝ)
    exact hz c
  rw [hr, hW]

theorem projected_pathPotential (q : SUPT.Job) (J : ℕ) (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W)
    (x : ContainerPath J) :
    SUPT.pathPotential (labelledPotential q J W) (projectedPath J (SUPT.length q) x) =
      - Thermal.Slab.timePotential W x := by
  have hi := AFD09.field_time_integrable W hW.1 hW.2.1 x
  rw [Thermal.Slab.timePotential, ite_eq_left hi, ← integral_neg, native_timeLaw_eq]
  unfold SUPT.pathPotential
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro u
  change -(∑ i, W (representative J (SUPT.length q)
      (projectConfiguration J (SUPT.length q) (x (Thermal.Slab.clampTime u))) i)) = _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact field_on_representative (SUPT.length q) J W hW.2.2 _ i

end SFLean.Full.W.RESID5.Path
