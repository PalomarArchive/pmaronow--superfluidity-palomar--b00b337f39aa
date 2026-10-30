module

public import SFLean.Full.NCRI.SlabGain
public import SFLean.Proofs.Skeleton.AreaVarianceArithmetic

@[expose] public section

/-! Proved HCR and floor-count assembly of Proposition 11.9. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def ScaledFamilyStatement (s : Spatial) : Prop :=
  ∃ δ : Duration, δ.val ≤ 2 ∧ ∃ Dmin : ℝ, 2 < Dmin ∧
    s.alpha0/(16*Real.log Dmin) ≤ 1/4 ∧ ∃ Csharp : ℝ, 0 < Csharp ∧ ∃ H₀ : ℕ,
      ScaledCoordinateStatement s δ Dmin Csharp H₀

theorem slabCount_lower (β δ : Duration) (h : δ.val < β.val) :
    β.val/(2*δ.val) ≤ (⌊β.val/δ.val⌋₊ : ℝ) := by
  let x := β.val/δ.val
  have hx : 1 ≤ x := by dsimp [x]; exact (le_div_iff₀ δ.property).2 (by simpa using h.le)
  have hf : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one x
  have ho : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have he : β.val/(2*δ.val) = x/2 := by dsimp [x]; ring
  rw [he]
  linarith

theorem scaled_coordinate (hHeight : HeightBoundsStatement)
    (hSurgery : GenericSurgeryStatement) (hGainId : MarkedGainIdentityStatement)
    (hHCR : ContainerSlabHCRStatement) (hPoint : MovePointwiseStatement)
    (hConditional : ConditionalAreaStatement) (hMixture : ConditionalMixtureStatement)
    (s : Spatial) (hs : spatialRanges s) (δ : Duration) (Dmin Csharp : ℝ) (H₀ : ℕ)
    (hDmin : 2 < Dmin) (hCs : 0 < Csharp)
    (hConstruct : ∀ (Ω : Set R3), geometric Ω → ∀ (x : R3) (R : ℝ), 0 < R →
      Metric.closedBall x (2*R) ⊆ Ω → ∀ K : LatticeScale,
      volumeConditions Ω R δ H₀ K → ∀ (N : ℕ) (α : ℝ) (T : Temperature),
      scaledConditions s Ω N K α T δ Dmin → ∃ W : MarkedSlab N,
      markedPhysical W Ω (latticeLength K) (α/density Ω N (latticeLength K)) T δ ∧
      markedInput W (height R K.val) (density Ω N (latticeLength K)) Csharp ∧
      markedRouteBounds W (height R K.val) ∧
      rowRegular W.sourceRows false δ (lowerRowMass (δ.val/2)) ∧
      rowRegular W.targetRows true δ (lowerRowMass (δ.val/2)) ∧
      rowIdentity W.moves W.sourceRows false ∧ rowIdentity W.moves W.targetRows true) :
    ScaledCoordinateStatement s δ Dmin Csharp H₀ := by
  intro Ω hΩ x R hR hball K hK N α T hp
  obtain ⟨W, hW, hInput, hRoutes, hSource, hTarget, hSourceId, hTargetId⟩ :=
    hConstruct Ω hΩ x R hR hball K hK N α T hp
  let D := density Ω N (latticeLength K)
  let H := height R K.val
  have hD : 0 < D := by have := hp.2.2.1; dsimp [D]; linarith
  have hα : 0 < α := by linarith [hs.1, hp.2.1.1]
  have hH : (0 : ℝ) < H := by have : 128 ≤ H := hK.2.2.2.1; exact_mod_cast (by omega : 0 < H)
  have hc : 0 < gainConstant := by norm_num [gainConstant]
  have hgpos : 0 < gainConstant*(H : ℝ)^2 := mul_pos hc (sq_pos_of_pos hH)
  have hg := completed_slab_gain hSurgery hGainId hPoint hConditional hMixture W Ω
    (latticeLength K) (α/D) T δ H D Csharp hW hInput hRoutes hSource hTarget hSourceId hTargetId
      hK.2.2.2.1 hK.2.2.2.2
  obtain ⟨hChi, hAcceptance, hPreservation⟩ := marked_chi hSurgery W H D Csharp hInput
  have hdiv : 0 < Csharp*D ^ (-(1/4) : ℝ)/(H : ℝ) := by positivity
  have hbound : SFLean.Variance.chiSq (W.model.μ.bind W.model.Q) W.model.μ ≤
      ENNReal.ofReal (Csharp*D ^ (-(1/4) : ℝ)/(H : ℝ)) := by
    apply (ENNReal.le_ofReal_iff_toReal_le hChi.2.2.1.ne hdiv.le).2
    exact hChi.2.2.2.trans hInput.2.2.2
  have hv := hHCR N W Ω (latticeLength K) (α/D) T δ hΩ hp.1 (div_pos hα hD)
    hp.2.2.2.2.2 hp.2.2.2.2.1 hW hChi.1 hChi.2.1
    (gainConstant*(H : ℝ)^2) (Csharp*D ^ (-(1/4) : ℝ)/(H : ℝ)) hgpos hdiv hg hbound
  have hnormalize : (⌊T.val⁻¹/δ.val⌋₊ : ℝ)*(gainConstant*(H : ℝ)^2)^2 /
      (Csharp*D ^ (-(1/4) : ℝ)/(H : ℝ)) =
      (⌊T.val⁻¹/δ.val⌋₊ : ℝ)*gainConstant^2*(H : ℝ)^5*D ^ (1/4 : ℝ)/Csharp := by
    rw [Real.rpow_neg hD.le]
    field_simp
    <;> ring
  rw [hnormalize] at hv
  have hHlower := (hHeight R K.val hR (by linarith [hK.2.1])).1
  have hcount := slabCount_lower (beta T) δ hp.2.2.2.2.1
  exact (SFLean.Skeleton.prop119_last hc hR (by exact_mod_cast K.property)
    hD (inv_pos.mpr T.property) hCs δ.property hcount hHlower).trans hv

theorem scaled_family (s : Spatial) (hs : bridgeSpatial s)
    (hLocal : Local.PackageStatement)
    (hRouting : AreaRoutingStatement) (hRouteArea : AreaRouteDictionaryStatement)
    (hScales : ScaleThresholdStatement)
    (hVolume : VolumeStatement) (hShape : ShapeScaleStatement) (hRotShape : ShapeRotationStatement)
    (hHeight : HeightBoundsStatement) (hCorner : NearestCornerStatement)
    (hCube : CubeRadiusStatement) (hDepth : CubeDepthStatement)
    (hPack : PackingStatement) (hNorm : NormalizerStatement) (hL2 : SlabL2Statement)
    (hSingle : SingleCollisionStatement) (hDet : DeterministicSupplyStatement s)
    (hSupply : ContainerJointSupplyStatement s) (hConstruct : ContainerConstructionStatement s)
    (hSurgery : GenericSurgeryStatement) (hGainId : MarkedGainIdentityStatement)
    (hHCR : ContainerSlabHCRStatement) (hPoint : MovePointwiseStatement)
    (hConditional : ConditionalAreaStatement) (hMixture : ConditionalMixtureStatement) :
    ScaledFamilyStatement s := by
  obtain ⟨δ, hδ, Dmin, hD, hT, Csharp, hCs, H₀, hW⟩ :=
    hConstruct hs hLocal hRouting hRouteArea hScales hVolume hShape hRotShape hHeight hCorner hCube hDepth
      hPack hNorm hL2 hSingle hDet hSupply
  exact ⟨δ, hδ, Dmin, hD, hT, Csharp, hCs, H₀,
    scaled_coordinate hHeight hSurgery hGainId hHCR hPoint hConditional hMixture
      s hs.1 δ Dmin Csharp H₀ hD hCs hW⟩

end SFLean.Full.NCRI
