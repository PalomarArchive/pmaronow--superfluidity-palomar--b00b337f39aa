module

public import SFLean.W.UFK27S.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK27S

open Contrib.BHYP Contrib.HFKA Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

def projectInput (G : Set (Periodic ι L)) :
    PeriodicL2 ι L →L[ℂ] physicalSpace (periodicFormDomain ι L G) :=
  (physicalSpace (periodicFormDomain ι L G)).orthogonalProjectionOnto

theorem projectInput_norm_le (G : Set (Periodic ι L)) (f : PeriodicL2 ι L) :
    ‖projectInput G f‖ ≤ ‖f‖ :=
  (physicalSpace (periodicFormDomain ι L G)).norm_orthogonalProjectionOnto_apply_le f

def extendedLaplace (G : Set (Periodic ι L))
    (P : ℝ → physicalSpace (periodicFormDomain ι L G) →L[ℂ]
      physicalSpace (periodicFormDomain ι L G)) (f : PeriodicL2 ι L) : PeriodicL2 ι L :=
  (OAI.HardSphere.semigroupLaplace
    (E := physicalSpace (periodicFormDomain ι L G)) P (projectInput G f) : PeriodicL2 ι L)

theorem periodicPhysicalSpace_mono {G H : Set (Periodic ι L)} (h : G ⊆ H) :
    physicalSpace (periodicFormDomain ι L G) ≤
      physicalSpace (periodicFormDomain ι L H) := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  exact image_mono (HFKA06.periodicFormDomain_mono ι L h)

theorem periodicInner_physical_closure {G : Set (Periodic ι L)} (hG : IsOpen G) :
    (⨆ n, physicalSpace (periodicFormDomain ι L (periodicInner G n))).topologicalClosure =
      physicalSpace (periodicFormDomain ι L G) := by
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal
    · exact iSup_le fun n => periodicPhysicalSpace_mono (periodicInner_subset G n)
    · exact isClosed_closure
  · let S := (⨆ n, physicalSpace
      (periodicFormDomain ι L (periodicInner G n))).topologicalClosure
    have hS : IsClosed (S : Set (PeriodicL2 ι L)) := isClosed_closure
    change physicalSpace (periodicFormDomain ι L G) ≤ S
    apply Submodule.topologicalClosure_minimal _ _ hS
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    have hc : Continuous (scalar : FormJet (PeriodicL2 ι L) ι → PeriodicL2 ι L) :=
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous
    apply closure_minimal ?_ (hS.preimage hc) hu
    intro w hw
    obtain ⟨f, hf, hfc, hfs, hfm, hfd, he⟩ := hw
    obtain ⟨n, hn⟩ := (periodicInner_compact_eventually hG hfc hfs).exists
    have hwn : w ∈ periodicFormDomain ι L (periodicInner G n) :=
      subset_closure ⟨f, hf, hfc, hn, hfm, hfd, he⟩
    apply (le_iSup (fun n => physicalSpace
      (periodicFormDomain ι L (periodicInner G n))) n).trans
        (Submodule.le_topologicalClosure _) (Submodule.le_topologicalClosure _
          (Submodule.subset_span ⟨w, hwn, rfl⟩))

theorem projectInput_inner_tendsto {G : Set (Periodic ι L)} (hG : IsOpen G)
    (f : physicalSpace (periodicFormDomain ι L G)) :
    Tendsto (fun n => (projectInput (periodicInner G n) (f : PeriodicL2 ι L) :
      PeriodicL2 ι L)) atTop (𝓝 (f : PeriodicL2 ι L)) := by
  have hm : Monotone (fun n => physicalSpace
      (periodicFormDomain ι L (periodicInner G n))) :=
    fun _ _ h => periodicPhysicalSpace_mono (periodicInner_mono G h)
  have ht := Submodule.starProjection_tendsto_closure_iSup
    (fun n => physicalSpace (periodicFormDomain ι L (periodicInner G n))) hm
      (f : PeriodicL2 ι L)
  have hmem : (f : PeriodicL2 ι L) ∈ (⨆ n, physicalSpace
      (periodicFormDomain ι L (periodicInner G n))).topologicalClosure := by
    rw [periodicInner_physical_closure hG]
    exact f.property
  rw [Submodule.starProjection_eq_self_iff.mpr hmem] at ht
  simpa only [Submodule.starProjection_apply, projectInput] using ht

theorem laplace_norm_le_of_contraction {H : Type} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (P : ℝ → H →L[ℂ] H)
    (hn : ∀ t, 0 ≤ t → ∀ f, ‖P t f‖ ≤ ‖f‖) (f : H)
    (hi : IntegrableOn (OAI.HardSphere.laplaceIntegrand P f) (Ioi (0 : ℝ))) :
    ‖OAI.HardSphere.semigroupLaplace P f‖ ≤ ‖f‖ := by
  unfold OAI.HardSphere.semigroupLaplace
  calc
    _ ≤ ∫ t in Ioi (0 : ℝ), ‖OAI.HardSphere.laplaceIntegrand P f t‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-t) * ‖f‖ := by
      apply integral_mono_ae hi.norm ((integrableOn_exp_neg_Ioi 0).mul_const ‖f‖)
      apply Eventually.of_forall
      intro t
      dsimp only [OAI.HardSphere.laplaceIntegrand]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hn _ (le_max_left _ _) f) (Real.exp_nonneg _)
    _ = ‖f‖ := by rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]

theorem lift_of_scalar_tendsto (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (g : PeriodicL2 ι L)
    (u : ℕ → FormJet (PeriodicL2 ι L) ι)
    (hu : ∀ n, u n ∈ HFKA06.weightedCore ι L κ G)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ n, ‖u n‖ ^ 2 ≤ B)
    (ht : Tendsto (fun n => scalar (u n)) atTop (𝓝 g)) :
    ∃ v : HFKA06.weightedCore ι L κ G,
      scalar (v : FormJet (PeriodicL2 ι L) ι) = g ∧ ‖v‖ ^ 2 ≤ B := by
  let := HFKA06.weightedCore_complete ι L κ hκ G
  let v (n : ℕ) : HFKA06.weightedCore ι L κ G := ⟨u n, hu n⟩
  let J : HFKA06.weightedCore ι L κ G →L[ℂ] PeriodicL2 ι L :=
    (physicalSpace (periodicFormDomain ι L G)).subtypeL.comp
      (HFKA06.formEmbedding ι L κ G)
  have hn (n : ℕ) : ‖v n‖ ≤ Real.sqrt B :=
    (Real.le_sqrt (norm_nonneg _) hB).mpr (hb n)
  obtain ⟨w, hw, he⟩ := OAI.HardSphere.exists_bounded_lift_of_tendsto J v hn ht
  refine ⟨w, he, ?_⟩
  calc
    ‖w‖ ^ 2 ≤ (Real.sqrt B) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hw
    _ = B := Real.sq_sqrt hB

end SFLean.Full.W.UFK27S
