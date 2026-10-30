module

public import SFLean.W.UFK08O.Continuity

@[expose] public section

/-! The exact leaf `SFLean.Full.Contrib.UFK.PeriodicZeroContinuityStatement`.

The vectors with a strong right limit at zero form a closed submodule of the carrier
(equicontinuity from contraction).  It contains the scalar components of the compact smooth
jets, which span a dense submodule of the closed scalar carrier.  With the proved composition
law and contraction, OAI's semigroup criterion gives clamped continuity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK08O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.Operators
open SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- Strong right limit at zero for every vector of the closed scalar carrier. -/
theorem tendsto_right_zero (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L))
    (hG : IsOpen G) (P : ℝ → Space ι L G →L[ℂ] Space ι L G)
    (hpair : Contrib.HFKA05.KernelPairingStatement (periodicLaw ι L)
      (periodicFormDomain ι L G) (periodicKernel ι L κ G (fun _ => 0)) P)
    (hz : ∀ t, t ≤ 0 → P t = 1)
    (hnorm : ∀ t, 0 ≤ t → ∀ v, ‖P t v‖ ≤ ‖v‖) (g : Space ι L G) :
    Tendsto (fun t : ℝ => P t g) (𝓝[>] 0) (𝓝 g) := by
  let E := Space ι L G
  let A : Submodule ℂ E :=
    { carrier := {v | Tendsto (fun t : ℝ => P t v) (𝓝[>] 0) (𝓝 v)}
      zero_mem' := by
        simp only [mem_setOf_eq, map_zero]
        exact tendsto_const_nhds
      add_mem' := by
        intro a b ha hb
        simp only [mem_setOf_eq, map_add] at ha hb ⊢
        exact ha.add hb
      smul_mem' := by
        intro c a ha
        simp only [mem_setOf_eq, map_smul] at ha ⊢
        exact ha.const_smul c }
  have hlip : ∀ t : ℝ, LipschitzWith 1 (P t) := fun t => by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
    by_cases ht : 0 ≤ t
    · exact hnorm t ht (a - b)
    · rw [hz t (le_of_not_ge ht)]
      rfl
  have hAclosed : IsClosed (A : Set E) :=
    (LipschitzWith.uniformEquicontinuous (fun t : ℝ => ⇑(P t)) 1 hlip).equicontinuous
      |>.isClosed_setOfPred_tendsto continuous_id
  have hgen : ∀ u ∈ periodicSmoothJets ι L G, ∃ hu : scalar u ∈ E, (⟨scalar u, hu⟩ : E) ∈ A := by
    rintro _ ⟨f, hfs, _, hts, hm, hg, rfl⟩
    have hmem : hm.toLp f ∈ E := smooth_scalar_mem hfs hts hm
    refine ⟨hmem, ?_⟩
    have hf : Continuous f := continuous_of_lift hfs.continuous
    have hfG : ∀ x, x ∉ G → f x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hts h))
    exact generator_tendsto κ hκ G hG P hpair hnorm f hf hfG hm hmem
  let B : Submodule ℂ (PeriodicL2 ι L) := A.map E.subtype
  have hB : (B : Set (PeriodicL2 ι L)) = Subtype.val '' (A : Set E) := by
    ext v
    simp [B]
  have hEclosed : IsClosed (E : Set (PeriodicL2 ι L)) := Submodule.isClosed_topologicalClosure _
  have hBclosed : IsClosed (B : Set (PeriodicL2 ι L)) := by
    rw [hB]
    exact hEclosed.isClosedEmbedding_subtypeVal.isClosedMap _ hAclosed
  have hspan : Submodule.span ℂ (scalar '' periodicSmoothJets ι L G) ≤ B := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hmem, hA⟩ := hgen u hu
    exact ⟨⟨scalar u, hmem⟩, hA, rfl⟩
  have hcl : (Submodule.span ℂ (scalar '' periodicSmoothJets ι L G)).topologicalClosure ≤ B :=
    Submodule.topologicalClosure_minimal _ hspan hBclosed
  have hE : E ≤ (Submodule.span ℂ (scalar '' periodicSmoothJets ι L G)).topologicalClosure := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hc : Continuous (scalar : FormJet (PeriodicL2 ι L) ι → PeriodicL2 ι L) :=
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous
    have h1 : scalar u ∈ closure (scalar '' periodicSmoothJets ι L G) :=
      map_mem_closure hc hu (fun v hv => mem_image_of_mem _ hv)
    rw [SetLike.mem_coe, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact closure_mono Submodule.subset_span h1
  obtain ⟨g', hg'A, hg'eq⟩ := hcl (hE g.property)
  have hgg : g' = g := Subtype.ext hg'eq
  rw [← hgg]
  exact hg'A

theorem PeriodicZeroContinuityStatement_holds :
    SFLean.Full.Contrib.UFK.PeriodicZeroContinuityStatement := by
  intro ι _ _ L κ hκ G hG P hpair hz g
  have hadd := UFK07S.PeriodicZeroCompositionStatement_holds ι L κ hκ G hG P hpair hz
  have hnorm : ∀ t, 0 ≤ t → ∀ v, ‖P t v‖ ≤ ‖v‖ := fun t ht v => by
    have h := UFK10S.PeriodicZeroGrowthStatement_holds ι L κ hκ G hG P hpair hz t ht v
    simpa only [zero_mul, Real.exp_zero, one_mul] using h
  have hzero : ∀ v, Tendsto (fun t : ℝ => P t v) (𝓝 0) (𝓝 (P 0 v)) := fun v => by
    rw [hz 0 le_rfl, ContinuousLinearMap.one_apply, ← nhdsLE_sup_nhdsGT]
    apply Tendsto.sup
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hz t ht]
      rfl
    · exact tendsto_right_zero κ hκ G hG P hpair hz hnorm v
  exact OAI.HardSphere.semigroup_clamped_continuous P hadd hnorm hzero g

end SFLean.Full.W.UFK08O
