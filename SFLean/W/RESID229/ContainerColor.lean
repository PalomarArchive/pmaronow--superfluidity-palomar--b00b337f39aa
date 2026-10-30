module

public import SFLean.Full.Contrib.RESID2.ContainerColor
public import SFLean.W.RESID14.All

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID229
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD29 SFLean.Full.Contrib.DEDUP18
open SFLean.Full.Contrib.RESID14
open SFLean.Full.W.RESID14

theorem ContainerColorRegisterDilationStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerColorRegisterDilationStatement := by
  intro p hp _hcontainer J O m σ l hm hσ _hk hl _hv
  let g := p.geometry
  let r := radius p
  let := THW008.configLaw_sigmaFinite g J
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Scalar g J) := by dsimp [Scalar]; infer_instance
  obtain ⟨c, hc⟩ := ProductCoordinatesStatement_holds g J
  let B := productSectorMap hm c
  let S := THW018.carrierSubmodule g r J true
  have hS : IsClosed (S : Set (Scalar g J)) := Submodule.isClosed_topologicalClosure _
  have hnorm (u : S) : (∑ j, ‖B j u‖ ^ 2) = ‖u‖ ^ 2 := by
    have hu := THW018.scalarCarrier_subset_physicalScalar g hp.1 r J true
      ((THW018.mem_carrierSubmodule g r J true u).mp u.property)
    simp only [B, productSectorMap, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map]
    simp_rw [THW071.colorSectorMap_norm_sq]
    change (∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
      ‖THW071.colorMultiplier hm (THW071.firstLabels J j.val) (u : Scalar g J)‖ ^ 2) =
        ‖(u : Scalar g J)‖ ^ 2
    exact THW071.colorMultiplier_numberSectors hm (u : Scalar g J) (hu.2 rfl)
  obtain ⟨U, P, I, hP, hblock⟩ := FiniteRegisterStatement_holds
    (Scalar g J) S hS (J+1) (by omega) B hnorm
  have hmem (k : ℕ) (hk : 0 < σ.weight k) : (σ.vector k).1 ∈ S := by
    apply (THW018.mem_carrierSubmodule g r J true _).mpr
    exact subset_closure ⟨σ.vector k, (hσ.2.2.1 k hk).1, rfl⟩
  have hspec := THW016.stateValid_spectral hσ
  have hmass (j : Fin (J+1)) :
      HasSum (fun k => σ.weight k * ‖B j (σ.vector k).1‖ ^ 2) (l.weight j) := by
    have hh := AFD25.sectorVector_mass σ hσ hm j
    rw [hl.1 j]
    simpa only [B, productSectorMap, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
      THW072.sectorWeight] using hh
  let d : ColorCoordinates g J :=
    ⟨U, P, fun j => (l.weight j)⁻¹ • sandwich (B j) σ, I, c.inside, c.outside⟩
  have hcompress (j : Fin (J+1)) :
      P j * encodedInput d σ * P j = Entropy.isometricImage (I j) (sandwich (B j) σ) := by
    apply compressed_input_eq hspec U (P j) (hP.1 j).1 (I j) (B j)
    intro k hk
    exact hblock j ⟨(σ.vector k).1, hmem k hk⟩
  have hweight (j : Fin (J+1)) : Entropy.sectorWeight (Entropy.coordinateBasis _)
      d.projection (encodedInput d σ) j = l.weight j := by
    change Entropy.trace _ (P j * encodedInput d σ * P j) = _
    rw [hcompress j]
    exact image_sandwich_trace hspec (I j) (B j) (hmass j)
  refine ⟨d, hP, hweight, ?_⟩
  intro j hj
  refine ⟨?_, hj, ?_⟩
  · change (Entropy.sectorWeight _ d.projection (encodedInput d σ) j)⁻¹ •
      (P j * encodedInput d σ * P j) = _
    rw [hweight, hcompress]
    apply ContinuousLinearMap.ext
    intro x
    simp only [d, Entropy.isometricImage, ContinuousLinearMap.comp_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply, map_smul]
  · intro a b
    obtain ⟨hint, heq⟩ := productSector_kernel hm hc hspec j d rfl rfl a b
    refine ⟨hint, ?_⟩
    change inner ℂ _ (((l.weight j)⁻¹ • sandwich (B j) σ) _) = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_apply, inner_smul_right, heq]
    congr 1
    norm_cast

end SFLean.Full.W.RESID229
