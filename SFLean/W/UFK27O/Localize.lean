module

public import SFLean.W.UFK27O.FreeGraph
public import SFLean.W.UFK07S.Smooth

@[expose] public section

/-! A whole-torus core jet whose scalar vanishes off a compact subset of an open set
lies in the core of that open set. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK27O

open Operators Contrib.BHYP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

theorem smooth_memLp_top {η : Periodic ι L → ℂ}
    (hη : ContDiff ℝ ∞ (fun x : ι → ℝ => η (periodicProject ι L x))) :
    MemLp η ∞ (periodicLaw ι L) := by
  letI := HFKA06.periodicLaw_finite ι L
  letI : Fact (0 < L.val) := ⟨L.property⟩
  exact (UFK07S.continuous_of_lift hη.continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem smooth_derivative_memLp_top {η : Periodic ι L → ℂ}
    (hη : ContDiff ℝ ∞ (fun x : ι → ℝ => η (periodicProject ι L x))) (i : ι) :
    MemLp (periodicDerivative ι L η i) ∞ (periodicLaw ι L) := by
  letI := HFKA06.periodicLaw_finite ι L
  letI : Fact (0 < L.val) := ⟨L.property⟩
  exact (UFK07S.continuous_derivative hη i).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Multiplication of a jet by a smooth periodic function, with the product rule. -/
def jetMul {η : Periodic ι L → ℂ}
    (hη : ContDiff ℝ ∞ (fun x : ι → ℝ => η (periodicProject ι L x)))
    (u : FormJet (PeriodicL2 ι L) ι) : FormJet (PeriodicL2 ι L) ι :=
  makeJet (OAI.L2Multiplier.clm η (smooth_memLp_top hη) (scalar u))
    (fun i => OAI.L2Multiplier.clm η (smooth_memLp_top hη) (gradient u i) +
      OAI.L2Multiplier.clm (periodicDerivative ι L η i)
        (smooth_derivative_memLp_top hη i) (scalar u))

theorem jetMul_continuous {η : Periodic ι L → ℂ}
    (hη : ContDiff ℝ ∞ (fun x : ι → ℝ => η (periodicProject ι L x))) :
    Continuous (jetMul hη) := by
  have hs : Continuous (scalar : FormJet (PeriodicL2 ι L) ι → PeriodicL2 ι L) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous
  have hg (i : ι) : Continuous (fun u : FormJet (PeriodicL2 ι L) ι => gradient u i) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) (some i)).continuous
  unfold jetMul makeJet
  apply (PiLp.continuous_toLp 2 (fun _ : Option ι => PeriodicL2 ι L)).comp
  apply continuous_pi
  intro p
  cases p with
  | none => exact (OAI.L2Multiplier.clm _ _).continuous.comp hs
  | some i =>
    exact ((OAI.L2Multiplier.clm _ _).continuous.comp (hg i)).add
      ((OAI.L2Multiplier.clm _ _).continuous.comp hs)

theorem jetMul_smooth {G : Set (Periodic ι L)} {η : Periodic ι L → ℂ}
    (hη : ContDiff ℝ ∞ (fun x : ι → ℝ => η (periodicProject ι L x)))
    (hηG : tsupport η ⊆ G) {u : FormJet (PeriodicL2 ι L) ι}
    (hu : u ∈ periodicSmoothJets ι L univ) : jetMul hη u ∈ periodicSmoothJets ι L G := by
  letI := HFKA06.periodicLaw_finite ι L
  letI : Fact (0 < L.val) := ⟨L.property⟩
  obtain ⟨f, hf, _, _, hfm, hfd, rfl⟩ := hu
  have hprod : ContDiff ℝ ∞ (fun x : ι → ℝ => (η * f) (periodicProject ι L x)) := by
    simpa [Pi.mul_apply] using hη.mul hf
  have hder := UFK29.periodicDerivative_mul ι L hη hf
  have hm : MemLp (η * f) 2 (periodicLaw ι L) :=
    (UFK07S.continuous_of_lift hprod.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hd (i : ι) : MemLp (periodicDerivative ι L (η * f) i) 2 (periodicLaw ι L) :=
    (UFK07S.continuous_derivative hprod i).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨η * f, hprod, HasCompactSupport.of_compactSpace _,
    tsupport_mul_subset_left.trans hηG, hm, hd, ?_⟩
  unfold jetMul
  congr 1
  · apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm η (smooth_memLp_top hη) (hfm.toLp f),
      hfm.coeFn_toLp, hm.coeFn_toLp] with x h1 h2 h3
    change (OAI.L2Multiplier.clm η _ (hfm.toLp f)) x = _
    rw [h1, h2, h3, Pi.mul_apply]
  · funext i
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (OAI.L2Multiplier.clm η (smooth_memLp_top hη)
        ((hfd i).toLp (periodicDerivative ι L f i)))
        (OAI.L2Multiplier.clm (periodicDerivative ι L η i)
          (smooth_derivative_memLp_top hη i) (hfm.toLp f)),
      OAI.L2Multiplier.coe_clm η (smooth_memLp_top hη)
        ((hfd i).toLp (periodicDerivative ι L f i)),
      OAI.L2Multiplier.coe_clm (periodicDerivative ι L η i)
        (smooth_derivative_memLp_top hη i) (hfm.toLp f),
      hfm.coeFn_toLp, (hfd i).coeFn_toLp, (hd i).coeFn_toLp] with x h0 h1 h2 h3 h4 h5
    change (OAI.L2Multiplier.clm η _ ((hfd i).toLp _) +
      OAI.L2Multiplier.clm (periodicDerivative ι L η i) _ (hfm.toLp f)) x = _
    rw [h0, Pi.add_apply, h1, h2, h3, h4, h5, hder]
    ring

theorem jetMul_mem {G : Set (Periodic ι L)} {η : Periodic ι L → ℂ}
    (hη : ContDiff ℝ ∞ (fun x : ι → ℝ => η (periodicProject ι L x)))
    (hηG : tsupport η ⊆ G) {u : FormJet (PeriodicL2 ι L) ι}
    (hu : u ∈ periodicFormDomain ι L univ) : jetMul hη u ∈ periodicFormDomain ι L G :=
  map_mem_closure (jetMul_continuous hη) hu fun _ hv => jetMul_smooth hη hηG hv

/-- Localization of whole-torus core jets with compactly supported scalar. -/
theorem core_of_compact_support {G K : Set (Periodic ι L)} (hG : IsOpen G)
    (hK : IsCompact K) (hKG : K ⊆ G) {u : FormJet (PeriodicL2 ι L) ι}
    (hu : u ∈ periodicFormDomain ι L univ)
    (hz : ∀ᵐ x ∂periodicLaw ι L, x ∉ K → scalar u x = 0) :
    u ∈ periodicFormDomain ι L G := by
  obtain ⟨η, hη, hη1, hηG⟩ := UFK07S.exists_smooth_cutoff ι L hK.isClosed hG hKG
  have hm := jetMul_mem hη hηG hu
  have hs : scalar (jetMul hη u) = scalar u := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm η (smooth_memLp_top hη) (scalar u), hz]
      with x h1 h2
    change (OAI.L2Multiplier.clm η _ (scalar u)) x = _
    rw [h1]
    by_cases hx : x ∈ K
    · rw [hη1 hx, Pi.one_apply, one_mul]
    · rw [h2 hx, mul_zero]
  have hdiff : u - jetMul hη u ∈ periodicFormDomain ι L univ := by
    rw [← HFKA06.periodicCore_eq ι L univ] at hu ⊢
    have hm' : jetMul hη u ∈ HFKA06.periodicCore ι L univ := by
      change jetMul hη u ∈ (HFKA06.periodicCore ι L univ : Set _)
      rw [HFKA06.periodicCore_eq]
      exact HFKA06.periodicFormDomain_mono ι L (subset_univ G) hm
    exact (HFKA06.periodicCore ι L univ).sub_mem hu hm'
  have hzero := UFK29.periodicCore_scalar_zero_implies_zero ι L (u - jetMul hη u) hdiff (by
    change scalar u - scalar (jetMul hη u) = 0
    rw [hs, sub_self])
  rw [sub_eq_zero.mp hzero]
  exact hm

end SFLean.Full.W.UFK27O
