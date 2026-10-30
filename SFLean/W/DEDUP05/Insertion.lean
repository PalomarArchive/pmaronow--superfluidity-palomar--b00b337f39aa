module

public import SFLean.Full.Contrib.DEDUP.Insertion
public import SFLean.W.DEDUP05.TorusInsertion
public import SFLean.W.DEDUP05.SmoothDomain
public import SFLean.W.DEDUP05.RatioApproximation

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem container_insertion_domain (U : Set Point) {r : ℝ} (hr : 0 < r)
    (w : Orbital) (hw : orbitalValid (.container U) w) (n : ℕ)
    (u : Jet (.container U) n) (hu : u ∈ formDomain (.container U) r n univ false) :
    ∃ v ∈ formDomain (.container U) r (n+1) univ false, insertionRelation r w u v := by
  let W : Point → ℂ := fun y => (w.value y : ℂ)
  have hW : ContDiff ℝ ∞ W := Complex.ofRealCLM.contDiff.comp hw.1
  have hWc : HasCompactSupport W := hw.2.1.1.comp_left (g := Complex.ofReal) rfl
  have hWs : tsupport W ⊆ U :=
    (tsupport_comp_subset (g := Complex.ofReal) (by simp) w.value).trans hw.2.1.2
  have : IsLocallyFiniteMeasure (pointLaw (.container U)) := by
    unfold pointLaw euclideanLaw realLaw
    infer_instance
  have hWm : MemLp W 2 (pointLaw (.container U)) := by
    apply (memLp_two_iff_integrable_sq_norm hW.continuous.aestronglyMeasurable).mpr
    simpa only [W, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hw.2.2.1
  have hWd (c : Fin 3) : MemLp (fun y => fderiv ℝ W y (Pi.single c 1)) 2
      (pointLaw (.container U)) :=
    (((hW.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hWc.fderiv_apply ℝ (Pi.single c 1)))
  let b : Config (n+1) → ℂ := fun Y => (containerRatio U r w Y : ℂ)
  obtain ⟨K,hK⟩ := containerRatio_lipschitz U r w hw n
  have hbm : MemLp b ∞ (configLaw (.container U) (n+1)) := by
    apply memLp_top_of_bound (Complex.continuous_ofReal.comp hK.continuous).aestronglyMeasurable 2
    apply Eventually.of_forall
    intro Y
    simpa only [b, Function.comp_def, Complex.norm_real, Real.norm_eq_abs] using containerRatio_bound U r w Y
  obtain ⟨ψ,C,ε,hs,hB,hC,hc,hε,ha⟩ := containerRatio_approximations U hr w hw n
  obtain ⟨v,hv,hrel⟩ := insertion_of_smooth_ratios hW hWc hWs hWm hWd b hbm
    ψ hs 2 C hB hC hc ε hε ha hu
  refine ⟨v,hv,?_⟩
  filter_upwards [hrel] with Y hY
  change v.1 Y = u.1 (Fin.tail Y) * (w.value (Y 0) : ℂ) * (containerRatio U r w Y : ℂ) at hY
  rw [normalized_container_factor U r w Y, Complex.ofReal_mul]
  exact hY.trans (mul_assoc _ _ _)

theorem InsertionDomainStatement_holds : SFLean.Full.Contrib.DEDUP.InsertionDomainStatement := by
  intro g hg r w n u hr hw hu hm
  cases g with
  | torus L => exact torus_InsertionDomainStatement_holds L hg r w n u hr hw hu hm
  | container U => exact container_insertion_domain U hr w hw n u hu

end SFLean.Full.W.DEDUP05
