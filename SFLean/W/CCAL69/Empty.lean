module

public import SFLean.Full.Contrib.CCAL69.TraceData

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL69
open SFLean.Full.Thermal.Energy

theorem labelled_jet_zero_of_no_unit (g : Geometry) (r : ℝ) (j : ℕ)
    (he : ¬ ∃ u ∈ formDomain g r j univ false, ‖u.1‖ = 1)
    {u : Jet g j} (hu : u ∈ formDomain g r j univ false) : u = 0 := by
  have hs : u.1 = 0 := by
    by_contra hne
    apply he
    refine ⟨(‖u.1‖⁻¹ : ℂ) • u,
      (SFLean.Full.W.THW005.domainSubmodule g r j univ false).smul_mem _ hu, ?_⟩
    simp [Prod.smul_fst, norm_smul, Complex.norm_real,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  exact SFLean.Full.W.THX001.form_scalar_injOn g r j univ false hu
    (SFLean.Full.W.THW005.domainSubmodule g r j univ false).zero_mem hs

theorem distinguished_level_top_of_empty (p : Parameters) (n : ℕ) (W : Point → ℝ)
    (he : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1)
    (k : ℕ) :
    minmaxOn (distinguishedDomain p.geometry (radius p) n) (fieldEnergy W) k = ⊤ := by
  unfold minmaxOn
  have hset : {e | ∃ S : Submodule ℂ (Jet p.geometry (n+1)),
      FiniteDimensional ℂ S ∧ Module.finrank ℂ S = k+1 ∧
      (S : Set (Jet p.geometry (n+1))) ⊆ distinguishedDomain p.geometry (radius p) n ∧
      e = levelSup (fieldEnergy W) S} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨S, _, hdim, hsub, _⟩
    have hbot : S = ⊥ := by
      apply le_antisymm _ bot_le
      intro u hu
      simpa only [Submodule.mem_bot] using
        labelled_jet_zero_of_no_unit p.geometry (radius p) (n+1) he (hsub hu).1
    subst S
    simp at hdim
  rw [hset, sInf_empty]

theorem distinguishedPartition_zero_of_empty (p : Parameters) (n : ℕ) (W : Point → ℝ)
    (he : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) :
    distinguishedPartition p (n+1) W = 0 := by
  simp only [distinguishedPartition, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
    ↓reduceIte]
  simp [distinguished_level_top_of_empty p n W he, heatWeight]

theorem empty_split_ae (p : Parameters) (hp : parametersValid p)
    (h : HeatKernelData p.geometry)
    (hh : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (he : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) :
    ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ Y : Config (n+1),
      splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X Y = 0 := by
  have hr : 0 < radius p := div_pos hp.2.2.1 hp.2.2.2.2
  have ht : 0 < p.T⁻¹/2 := div_pos (inv_pos.mpr hp.2.2.2.1) (by norm_num)
  have hz := (hh.2 (radius p) (n+1) W hr (by omega) hW).2.1 he (p.T⁻¹/2) ht
  filter_upwards [hz] with X hX
  intro Y
  apply integral_eq_zero_of_ae
  filter_upwards [hX] with Z hZ
  simp [hZ]

theorem distinguished_trace_of_empty (p : Parameters) (hp : parametersValid p)
    (h : HeatKernelData p.geometry)
    (hh : SFLean.Full.Fix2.THM1.LabelledHeatResolutionStatementV2 p.geometry h)
    (n : ℕ) (W : Point → ℝ) (hW : boundedField W)
    (he : ¬ ∃ u ∈ formDomain p.geometry (radius p) (n+1) univ false, ‖u.1‖ = 1) :
    distinguishedPartition p (n+1) W = ENNReal.ofReal ((n.factorial : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin n), ∫⁻ X : Config (n+1), ENNReal.ofReal
        (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X))
        ∂configLaw p.geometry (n+1) := by
  rw [distinguishedPartition_zero_of_empty p n W he]
  have hz (π : Equiv.Perm (Fin n)) :
      (∫⁻ X : Config (n+1), ENNReal.ofReal
        (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X))
        ∂configLaw p.geometry (n+1)) = 0 := by
    have hzero : (fun X : Config (n+1) => ENNReal.ofReal
        (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X)))
        =ᵐ[configLaw p.geometry (n+1)] fun _ => 0 := by
      filter_upwards [empty_split_ae p hp h hh n W hW he] with X hX
      simp [hX]
    simpa using lintegral_congr_ae hzero
  simp only [hz, Finset.sum_const_zero, mul_zero]

end SFLean.Full.W.CCAL69
