module

public import SFLean.Full.Contrib.RESID303.Energy
public import SFLean.W.THW007.Core
public import SFLean.W.RESID313.Restriction

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID402S
open Thermal.Energy Contrib.RESID303

def hilbertDomain {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j)) :
    Set (Operators.FormJet (Scalar g j) (Direction j)) :=
  (THW007.jetEquiv g j) ⁻¹' (D : Set (Jet g j))

theorem hilbert_scalar_image {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j)) :
    Operators.scalar '' hilbertDomain D =
      (D.map (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)) : Set (Scalar g j)) := by
  ext f
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨THW007.jetEquiv g j u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(THW007.jetEquiv g j).symm u, ?_, rfl⟩
    change THW007.jetEquiv g j ((THW007.jetEquiv g j).symm u) ∈ D
    simpa only [ContinuousLinearEquiv.apply_symm_apply, SetLike.mem_coe] using hu

theorem hilbert_carrier_eq {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j)) :
    Operators.physicalSpace (hilbertDomain D) = energyCarrier D := by
  simp only [Operators.physicalSpace, hilbert_scalar_image, Submodule.span_eq, energyCarrier]

def hilbertCarrierEquiv {g : Geometry} {j : ℕ} (D : Submodule ℂ (Jet g j)) :
    energyCarrier D ≃ₗᵢ[ℂ] Operators.physicalSpace (hilbertDomain D) :=
  LinearIsometryEquiv.ofEq _ _ (hilbert_carrier_eq D).symm

theorem family_of_kernelEnergy {g : Geometry} {j : ℕ}
    (D : Submodule ℂ (Jet g j)) (W : Point → ℝ)
    (K : Defs.Paths.Duration → Config j → Config j → ℂ) (M : ℝ)
    (h : Contrib.BHYP.KernelEnergyStatement (configLaw g j) (hilbertDomain D)
      (fun u => fieldEnergy W (THW007.jetEquiv g j u)) K M) :
    ∃ P : ℝ → energyCarrier D →L[ℂ] energyCarrier D,
      FormEnergyFamily D W P M ∧
      ∀ t (ht : 0 < t) (f g' : energyCarrier D),
        Integrable (Contrib.BHYP.kernelPair (configLaw g j) (K ⟨t, ht⟩) f g')
          ((configLaw g j).prod (configLaw g j)) ∧
        inner ℂ g' (P t f) = ∫ z,
          Contrib.BHYP.kernelPair (configLaw g j) (K ⟨t, ht⟩) f g' z
            ∂((configLaw g j).prod (configLaw g j)) := by
  let : CompleteSpace (energyCarrier D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨Q, hk, hz, hm, hc, hs, hb, hd, hv⟩ := h
  let e := hilbertCarrierEquiv D
  let P : ℝ → energyCarrier D →L[ℂ] energyCarrier D :=
    fun t => e.symm.conjStarAlgEquiv (Q t)
  have hi (t : ℝ) (f g' : energyCarrier D) :
      inner ℂ g' (P t f) = inner ℂ (e g') (Q t (e f)) := by
    change inner ℂ g' (e.symm (Q t (e f))) = _
    rw [← e.inner_map_map g' (e.symm (Q t (e f))), e.apply_symm_apply]
  have hdom (f : energyCarrier D) :
      (∃ u ∈ hilbertDomain D, Operators.scalar u = (e f : Scalar g j)) ↔
        ∃ u ∈ D, u.1 = (f : Scalar g j) := by
    constructor
    · rintro ⟨u, hu, huf⟩
      exact ⟨THW007.jetEquiv g j u, hu, huf⟩
    · rintro ⟨u, hu, huf⟩
      refine ⟨(THW007.jetEquiv g j).symm u, ?_, huf⟩
      simpa only [hilbertDomain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply,
        SetLike.mem_coe] using hu
  refine ⟨P, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · change e.symm.conjStarAlgEquiv (Q 0) = 1
    rw [hz]
    exact e.symm.conjStarAlgEquiv.map_one
  · intro s t hss htt
    change e.symm.conjStarAlgEquiv (Q (s+t)) = _
    rw [hm s t hss htt]
    exact map_mul e.symm.conjStarAlgEquiv (Q s) (Q t)
  · intro f
    exact e.symm.continuous.comp (hc (e f))
  · intro t ht
    change star (e.symm.conjStarAlgEquiv (Q t)) = e.symm.conjStarAlgEquiv (Q t)
    exact (e.symm.conjStarAlgEquiv.map_star' (Q t)).symm.trans
      (congrArg e.symm.conjStarAlgEquiv (hs t ht).star_eq)
  · intro t ht f
    change ‖e.symm (Q t (e f))‖ ≤ _
    simpa only [e.symm.norm_map, e.norm_map] using hb t ht (e f)
  · intro f
    simpa only [hi, e.norm_map] using (hd (e f)).trans (hdom f)
  · intro u hu f huf
    have hu' : (THW007.jetEquiv g j).symm u ∈ hilbertDomain D := by
      simpa only [hilbertDomain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply,
        SetLike.mem_coe] using hu
    simpa only [hi, e.norm_map, ContinuousLinearEquiv.apply_symm_apply] using
      hv ((THW007.jetEquiv g j).symm u) hu' (e f) huf
  · intro t ht f g'
    obtain ⟨hki, hkp⟩ := hk t ht (e f) (e g')
    exact ⟨hki, (hi t f g').trans hkp⟩

def carrierInclusion {g : Geometry} {j : ℕ} {D E : Submodule ℂ (Jet g j)}
    (h : energyCarrier E ≤ energyCarrier D) : energyCarrier E →ₗᵢ[ℂ] energyCarrier D where
  toLinearMap := Submodule.inclusion h
  norm_map' _ := rfl

/-- Restriction keeps the complete small-time criterion and the same field energy. -/
theorem family_restrict {g : Geometry} {j : ℕ}
    (D E : Submodule ℂ (Jet g j)) (hED : E ≤ D)
    (hcar : energyCarrier E ≤ energyCarrier D)
    (W : Point → ℝ) (P : ℝ → energyCarrier D →L[ℂ] energyCarrier D) (M : ℝ)
    (hP : FormEnergyFamily D W P M)
    (hinv : ∀ t, 0 ≤ t → ∀ f : energyCarrier E,
      ((P t (carrierInclusion hcar f)) : Scalar g j) ∈ energyCarrier E)
    (hlift : ∀ f : energyCarrier E,
      (∃ u ∈ D, u.1 = (f : Scalar g j)) → ∃ u ∈ E, u.1 = (f : Scalar g j)) :
    ∃ Q : ℝ → energyCarrier E →L[ℂ] energyCarrier E,
      FormEnergyFamily E W Q M ∧
      ∀ t, 0 ≤ t → ∀ f : energyCarrier E,
        carrierInclusion hcar (Q t f) = P t (carrierInclusion hcar f) := by
  let : CompleteSpace (energyCarrier D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let : CompleteSpace (energyCarrier E) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let i := carrierInclusion hcar
  let Q := fun t => RESID313.compress i (P t)
  have ha (t : ℝ) (ht : 0 ≤ t) (f : energyCarrier E) : i (Q t f) = P t (i f) := by
    apply RESID313.compress_action i (P t) _ f
    intro f
    exact ⟨⟨_, hinv t ht f⟩, rfl⟩
  have hi (t : ℝ) (ht : 0 ≤ t) (f k : energyCarrier E) :
      inner ℂ k (Q t f) = inner ℂ (i k) (P t (i f)) := by
    rw [← ha t ht f, i.inner_map_map]
  refine ⟨Q, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ha⟩
  · apply ContinuousLinearMap.ext
    intro f
    change i.toContinuousLinearMap.adjoint (P 0 (i f)) = f
    rw [hP.1]
    exact congrArg (fun A : energyCarrier E →L[ℂ] energyCarrier E => A f) i.adjoint_comp_self
  · intro s t hs ht
    apply ContinuousLinearMap.ext
    intro f
    apply i.injective
    rw [ContinuousLinearMap.comp_apply, ha (s+t) (add_nonneg hs ht), ha s hs,
      ha t ht, hP.2.1 s t hs ht]
    rfl
  · intro f
    exact i.toContinuousLinearMap.adjoint.continuous.comp (hP.2.2.1 (i f))
  · intro t ht
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f k
    change inner ℂ (Q t f) k = inner ℂ f (Q t k)
    rw [← i.inner_map_map (Q t f) k, ha t ht]
    exact ((hP.2.2.2.1 t ht).isSymmetric (i f) (i k)).trans (hi t ht k f).symm
  · intro t ht f
    rw [← i.norm_map (Q t f), ha t ht]
    simpa only [i.norm_map] using hP.2.2.2.2.1 t ht (i f)
  · intro f
    have hh : (∃ u ∈ D, u.1 = (i f : Scalar g j)) ↔
        ∃ u ∈ E, u.1 = (f : Scalar g j) :=
      ⟨hlift f, fun ⟨u, hu, hs⟩ => ⟨u, hED hu, hs⟩⟩
    apply Iff.trans ?_ ((hP.2.2.2.2.2.1 (i f)).trans hh)
    constructor <;> rintro ⟨C, hC, hCt⟩ <;> refine ⟨C, hC, fun t ht ht1 => ?_⟩
    · simpa only [i.norm_map, ← hi t ht.le f f] using hCt t ht ht1
    · simpa only [i.norm_map, ← hi t ht.le f f] using hCt t ht ht1
  · intro u hu f hs
    apply (hP.2.2.2.2.2.2 u (hED hu) (i f) hs).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [i.norm_map, ← hi t ht.le]

end SFLean.Full.W.RESID402S
