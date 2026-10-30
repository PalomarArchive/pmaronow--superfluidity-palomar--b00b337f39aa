module

public import SFLean.W.ARM13.Minmax
public import SFLean.W.ARM13.Kernel

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM13
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.ARM
open SFLean.Full.Contrib.SUPT

attribute [local irreducible] SFLean.Full.Defs.Paths.killedKernel

theorem project_fixNew (n : ℕ) (L : OAI.HardSphere.Length)
    (σ : Equiv.Perm (Fin n)) (X : Config (n+1)) :
    OAI.HardSphere.project (n+1) L (fixNewPermutation (n+1) (by omega) σ X) =
      SFLean.Full.Normal.oldPermute σ (OAI.HardSphere.project (n+1) L X) := by
  funext i c
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [fixNewPermutation, SFLean.Full.Normal.oldPermute, OAI.HardSphere.project]
  · simp [fixNewPermutation, SFLean.Full.Normal.oldPermute, OAI.HardSphere.project]
    rfl

theorem fixedTrace_eq_normal (hstart : StartLawStatement) (q : Job)
    (hT : 0 < q.T.val) (n : ℕ) :
    fixedTrace q (n+1) (by omega) = (n.factorial : ℝ≥0∞)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n),
        ∫⁻ X in SFLean.Full.Operators.torusAllowed (n+1) (length q)
          (radius (energyParameters q)),
          SFLean.Full.Defs.Paths.killedKernel (n+1) (length q)
            (radius (energyParameters q)) ⟨q.T.val⁻¹, inv_pos.mpr hT⟩ X
            (SFLean.Full.Normal.oldPermute σ X)
          ∂SFLean.Full.Operators.torusLaw (n+1) (length q) := by
  let t : SFLean.Full.Defs.Paths.Duration := ⟨q.T.val⁻¹, inv_pos.mpr hT⟩
  have hp : MeasurePreserving (OAI.HardSphere.project (n+1) (length q))
      (configLaw (.torus (length q)) (n+1))
      (SFLean.Full.Operators.torusLaw (n+1) (length q)) := by
    simpa only [OPW009.torusLaw_eq, THW003.quotientLaw] using
      THW003.project_preserving (n+1) (length q)
  simp only [fixedTrace, Nat.add_sub_cancel_right]
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  let f (X : OAI.HardSphere.Configuration (n+1) (length q)) : ℝ≥0∞ :=
    SFLean.Full.Defs.Paths.killedKernel (n+1) (length q)
      (radius (energyParameters q)) t X (SFLean.Full.Normal.oldPermute σ X)
  have hm : Measurable f :=
    (NIX021.measurable_killedKernel (n+1) (length q) (radius (energyParameters q)) t).comp
      (measurable_id.prodMk (NIX021.oldPermute_measurePreserving σ).measurable)
  calc
    _ = ∫⁻ X : Config (n+1), f (OAI.HardSphere.project (n+1) (length q) X)
        ∂configLaw (.torus (length q)) (n+1) := by
      apply lintegral_congr
      intro X
      rw [splitKernel_eq_killedKernel hstart (n+1) (length q)
        (radius (energyParameters q)) t, ENNReal.ofReal_toReal
          (FOX011.killedKernel_ne_top _ _ _ _ _ _), project_fixNew]
    _ = ∫⁻ X, f X ∂SFLean.Full.Operators.torusLaw (n+1) (length q) := by
      rw [← hp.map_eq, lintegral_map hm hp.measurable]
    _ = _ := by
      symm
      apply setLIntegral_eq_of_support_subset
      intro X hX
      by_contra hout
      exact hX (NIX020.killedKernel_zero_outside _ _ _ _ _ _ hout)

theorem normal_allowed_nonempty_of_distinguished {n : ℕ} {L : OAI.HardSphere.Length}
    {r : ℝ} (u : Jet (.torus L) (n+1))
    (hu : u ∈ distinguishedDomain (.torus L) r n) (hn : ‖u.1‖ = 1) :
    (SFLean.Full.Operators.torusAllowed (n+1) L r).Nonempty := by
  let v := normalJetEquiv (n+1) L u
  have hv : v ∈ SFLean.Full.Normal.distinguishedDomain n L r := by
    rw [← normalJetEquiv_distinguishedDomain]
    exact ⟨u, hu, rfl⟩
  have hc : SFLean.Full.Operators.scalar v ∈
      SFLean.Full.Operators.physicalSpace (SFLean.Full.Normal.distinguishedDomain n L r) :=
    (Submodule.le_topologicalClosure _)
      (Submodule.subset_span ⟨v, hv, rfl⟩)
  have hs := (CC01.OldLabel.mem_oldPhysicalModule n L r _).mp
    (CC01.OldLabel.distinguishedSpace_subset_oldPhysical n L r hc)
  by_contra he
  have hz : SFLean.Full.Operators.scalar v = 0 := by
    apply Lp.ext
    filter_upwards [hs.1, Lp.coeFn_zero ℂ 2 (SFLean.Full.Operators.torusLaw (n+1) L)]
      with X hX h0
    rw [h0]
    exact hX (fun h => he ⟨X, h⟩)
  have hvn : ‖SFLean.Full.Operators.scalar v‖ = 1 :=
    (normalJetEquiv_scalar_norm (n+1) L u).trans hn
  rw [hz, norm_zero] at hvn
  exact zero_ne_one hvn

theorem DistinguishedTraceStatement_holds :
    SFLean.Full.Contrib.ARM.DistinguishedTraceStatement := by
  intro _hheat _hbound hstart _hfk _hproduct _hminmax q hq n E v hv
  have hr : 0 < radius (energyParameters q) := div_pos hq.2.2.1 hq.2.2.2.2
  have hT : 0 < q.T.val := hq.2.2.2.1
  have hne := normal_allowed_nonempty_of_distinguished (v 0) (hv.2.2.2.2 0).1
    (hv.2.2.1.norm_eq_one 0)
  rw [distinguishedPartition_eq_normal, fixedTrace_eq_normal hstart q hT n]
  exact CC01.DistinguishedPermutationTraceStatement_holds n (length q)
    (radius (energyParameters q)) ⟨q.T.val⁻¹, inv_pos.mpr hT⟩ hr hne

end SFLean.Full.W.ARM13
