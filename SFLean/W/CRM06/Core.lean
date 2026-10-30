module

public import SFLean.W.CRM06.Coordinates

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff
namespace SFLean.Full.W.CRM06
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CRM

theorem scalarEquiv_from_toLp (h : FlatLawStatement) (U : Set Point) (j : ℕ)
    {f : SFLean.Full.Contrib.BHYP.Euclidean (Direction j) → ℂ}
    (hf : MemLp f 2 (SFLean.Full.Contrib.BHYP.euclideanLaw (Direction j))) :
    scalarEquiv h U j ((hf.comp_measurePreserving (h U j)).toLp (f ∘ flatEquiv j)) =
      hf.toLp f :=
  (scalarEquiv h U j).apply_symm_apply (hf.toLp f)

/-- Transport the compact smooth tests before taking either graph closure. -/
theorem smoothCore_image (h : FlatLawStatement) (U : Set Point) (r : ℝ) (j : ℕ) :
    jetEquiv h U j '' smoothCore (.container U) r j univ false =
      SFLean.Full.Contrib.BHYP.euclideanSmoothJets (Direction j) (flatDomain U r j) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨f, hs, _, hc, ht, _, hf, hd, rfl⟩, rfl⟩
    let f' := f ∘ (flatEquiv j).symm
    have hdif : Differentiable ℝ f := hs.differentiable (by simp)
    have hf' : MemLp f' 2 (SFLean.Full.Contrib.BHYP.euclideanLaw (Direction j)) :=
      hf.comp_measurePreserving (flat_inverse_preserving h U j)
    have hd' (p : Direction j) : MemLp
        (SFLean.Full.Contrib.BHYP.euclideanDerivative (Direction j) f' p) 2
        (SFLean.Full.Contrib.BHYP.euclideanLaw (Direction j)) := by
      rw [derivative_to_flat j hdif p]
      exact (hd p).comp_measurePreserving (flat_inverse_preserving h U j)
    refine ⟨f', hs.comp (flatEquiv j).symm.contDiff,
      hc.comp_homeomorph (flatEquiv j).symm.toHomeomorph, ?_, hf', hd', ?_⟩
    · intro x hx
      have hx' := tsupport_comp_subset_preimage f (flatEquiv j).symm.continuous hx
      exact ⟨(flatEquiv j).symm x, ht hx', (flatEquiv j).apply_symm_apply x⟩
    · apply WithLp.ofLp_injective 2
      funext p
      cases p with
      | none => exact scalarEquiv_toLp h U j hf
      | some p =>
        change scalarEquiv h U j ((hd p).toLp (derivative j f p)) =
          (hd' p).toLp (SFLean.Full.Contrib.BHYP.euclideanDerivative (Direction j) f' p)
        rw [scalarEquiv_toLp]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun x =>
          (congrFun (derivative_to_flat j hdif p) x).symm)
  · rintro _ ⟨f, hs, hc, ht, hf, hd, rfl⟩
    let f' := f ∘ flatEquiv j
    have hdif : Differentiable ℝ f := hs.differentiable (by simp)
    have hf' : MemLp f' 2 (configLaw (.container U) j) := hf.comp_measurePreserving (h U j)
    have hd' (p : Direction j) : MemLp (derivative j f' p) 2 (configLaw (.container U) j) := by
      rw [derivative_from_flat j hdif p]
      exact (hd p).comp_measurePreserving (h U j)
    refine ⟨(hf'.toLp f', fun p => (hd' p).toLp (derivative j f' p)),
      ⟨f', hs.comp (flatEquiv j).contDiff, trivial,
        hc.comp_homeomorph (flatEquiv j).toHomeomorph, ?_, by simp, hf', hd', rfl⟩, ?_⟩
    · intro X hX
      have hX' := ht (tsupport_comp_subset_preimage f (flatEquiv j).continuous hX)
      obtain ⟨Y, hY, heq⟩ := hX'
      exact (flatEquiv j).injective heq ▸ hY
    · apply WithLp.ofLp_injective 2
      funext p
      cases p with
      | none => exact scalarEquiv_from_toLp h U j hf
      | some p =>
        change scalarEquiv h U j ((hd' p).toLp (derivative j f' p)) =
          (hd p).toLp (SFLean.Full.Contrib.BHYP.euclideanDerivative (Direction j) f p)
        have heq : (hd' p).toLp (derivative j f' p) =
            ((hd p).comp_measurePreserving (h U j)).toLp
              (SFLean.Full.Contrib.BHYP.euclideanDerivative (Direction j) f p ∘ flatEquiv j) :=
          MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun X =>
            congrFun (derivative_from_flat j hdif p) X)
        rw [heq]
        exact scalarEquiv_from_toLp h U j (hd p)

theorem formDomain_image (h : FlatLawStatement) (U : Set Point) (r : ℝ) (j : ℕ) :
    jetEquiv h U j '' formDomain (.container U) r j univ false =
      SFLean.Full.Contrib.BHYP.euclideanFormDomain (Direction j) (flatDomain U r j) := by
  exact ((jetEquiv h U j).toHomeomorph.image_closure _).trans
    (congrArg closure (smoothCore_image h U r j))

theorem EuclideanJetTransportStatement_holds :
    SFLean.Full.Contrib.CRM.EuclideanJetTransportStatement := by
  intro h U hg r j _
  exact ⟨flatDomain_open U hg r j, scalarEquiv h U j, jetEquiv h U j,
    scalarEquiv_flat_ae h U j,
    fun u => ⟨jetEquiv_scalar h U j u, jetEquiv_kinetic h U j u⟩,
    formDomain_image h U r j⟩

end SFLean.Full.W.CRM06
