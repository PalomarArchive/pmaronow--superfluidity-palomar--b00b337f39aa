module

public import SFLean.W.MGX015.AreaAssembly
public import SFLean.Full.Magnetic.AreaInputs

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX015
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem wiener_two_piece_additivity (s : Time) (hs0 : 0 < s.val) (hs1 : s.val < 1) :
    ∀ᵐ w ∂wiener3, ∀ a : R3,
      singleArea a w = singleArea a (segment zeroTime s w) +
        singleArea a (segment s oneTime w) := by
  have hp : validPartition (n := 2) ![zeroTime, s, oneTime] := by
    refine ⟨rfl, rfl, Fin.strictMono_iff_lt_succ.2 ?_⟩
    intro i
    fin_cases i
    · exact hs0
    · exact hs1
  filter_upwards [wiener_partition_additivity 2 _ hp] with w hw
  intro a
  simpa [pieceArea, Fin.sum_univ_succ] using hw a

theorem affine_two_piece_additivity (s : Time) (hs0 : 0 < s.val) (hs1 : s.val < 1)
    (c : ℝ) (hc : c ≠ 0) (X a : R3) :
    ∀ᵐ w ∂wiener3,
      singleArea a (affinePath c X w) =
        singleArea a (segment zeroTime s (affinePath c X w)) +
        singleArea a (segment s oneTime (affinePath c X w)) := by
  let b : R3 := c⁻¹ • (a-X)
  have hb : c • b + X = a := by
    dsimp [b]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
    abel
  have harea (y : SFLean.Full.Area.Path) :
      singleArea a (affinePath c X y) = c^2 • singleArea b y := by
    simpa only [hb] using algebra_package.2.2.1 b X c y
  filter_upwards [wiener_two_piece_additivity s hs0 hs1] with w hw
  change singleArea a (affinePath c X w) =
    singleArea a (affinePath c X (segment zeroTime s w)) +
    singleArea a (affinePath c X (segment s oneTime w))
  rw [harea, harea, harea, hw b, smul_add]

def particleNoise {N : ℕ} (i : Fin N)
    (w : Direction N → C(Time, ℝ)) : SFLean.Full.Area.Path :=
  ARW021.collectPaths (fun c => w (i,c))

theorem particleNoise_preserving (N : ℕ) (i : Fin N) :
    MeasurePreserving (particleNoise i) (SFLean.Full.Magnetic.coordinateWiener N) wiener3 := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let : IsProbabilityMeasure wiener := by unfold wiener; infer_instance
  have hcur : MeasurePreserving
      (fun w : Direction N → C(Time, ℝ) => fun j c => w (j,c))
      (SFLean.Full.Magnetic.coordinateWiener N)
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => wiener))) := by
    refine ⟨by fun_prop, ?_⟩
    convert (Measure.infinitePi_map_curry
      (fun (_ : Fin N) (_ : Fin 3) => wiener)) using 1 <;>
      simp only [Measure.infinitePi_eq_pi, SFLean.Full.Magnetic.coordinateWiener,
        MeasurableEquiv.coe_curry]
    rfl
  have hcoords := (measurePreserving_eval
    (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => wiener)) i).comp hcur
  have hcollect : MeasurePreserving ARW021.collectPaths
      (Measure.pi (fun _ : Fin 3 => wiener)) wiener3 := by
    refine ⟨ARW021.continuous_collectPaths.measurable, ?_⟩
    rw [ARW021.wiener3_eq_collectPaths]
    rfl
  exact hcollect.comp hcoords

theorem clamp_segmentTime (u v r : Time) :
    SFLean.Full.Magnetic.clampTime ((1-r.val)*u.val+r.val*v.val) = segmentTime u v r := by
  apply Subtype.ext
  exact min_eq_right (max_le_iff.mpr
    ⟨zero_le_one, (segmentTime u v r).property.2⟩) |>.trans
      (max_eq_right (segmentTime u v r).property.1)

theorem particle_piece (N : ℕ) (x : ContainerPath N) (i : Fin N) (u v : Time) :
    containerParticlePath N (SFLean.Full.Magnetic.piece x u v) i =
      segment u v (containerParticlePath N x i) := by
  ext r
  simp only [containerParticlePath, SFLean.Full.Magnetic.piece, SFLean.Full.Area.segment,
    ContinuousMap.coe_mk, clamp_segmentTime]

theorem particle_trajectory (N : ℕ) (t : ℝ) (X : Start N)
    (w : Direction N → C(Time, ℝ)) (i : Fin N) :
    containerParticlePath N (SFLean.Full.Magnetic.euclideanTrajectory N t X w) i =
      affinePath (Real.sqrt (2*t)) (X i) (particleNoise i w) := by
  ext r c
  change X i c + Real.sqrt (2*t) * w (i,c) r =
    Real.sqrt (2*t) * w (i,c) r + X i c
  ring

theorem N4FreeAdditivityStatement_holds : SFLean.Full.Magnetic.N4FreeAdditivityStatement := by
  intro N t X a s ht hs0 hs1
  have hc : Real.sqrt (2*t) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hi (i : Fin N) : ∀ᵐ w ∂SFLean.Full.Magnetic.coordinateWiener N,
      singleArea a (containerParticlePath N
        (SFLean.Full.Magnetic.euclideanTrajectory N t X w) i) =
      singleArea a (containerParticlePath N
        (SFLean.Full.Magnetic.piece (SFLean.Full.Magnetic.euclideanTrajectory N t X w)
          zeroTime s) i) +
      singleArea a (containerParticlePath N
        (SFLean.Full.Magnetic.piece (SFLean.Full.Magnetic.euclideanTrajectory N t X w)
          s oneTime) i) := by
    have h := (particleNoise_preserving N i).quasiMeasurePreserving.ae
      (affine_two_piece_additivity s hs0 hs1 _ hc (X i) a)
    simpa only [particle_piece, particle_trajectory] using h
  filter_upwards [ae_all_iff.2 hi] with w hw
  simpa only [SFLean.Full.Magnetic.euclideanArea, Finset.sum_add_distrib] using
    Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hw i)

end SFLean.Full.W.MGX015
