module

public import SFLean.Full.Contrib.CC01.Rot.Inputs
public import SFLean.W.MGX119.Density
public import SFLean.W.MGX104.BoundaryComposition

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Contrib.CC01.Rot
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.W

def labelledCarrier (p : Problem) : Submodule ℂ (Hilbert p) :=
  Operators.physicalSpace (formDomain p)

theorem test_mem_carrier (p : Problem) {f : State p → ℂ} (hf : Test p f)
    (hm : MemLp f 2 (Operators.torusLaw p.N p.M)) : hm.toLp f ∈ labelledCarrier p := by
  have hg : ∀ d, MemLp (Operators.torusDerivative p.N p.M f d) 2
      (Operators.torusLaw p.N p.M) := fun d => MGX042.smooth_memLp (MGX042.torus_partial_smooth hf.1 d)
  have hu : testJet p f ∈ smoothJets p := by
    refine ⟨f, hf.1, hf.2.1, hf.2.2, hm, hg, ?_⟩
    exact MGX107.testJet_eq p f hm hg
  have he : Operators.scalar (testJet p f) = hm.toLp f := by
    simp [testJet, toL2, hm, Operators.scalar, Operators.makeJet]
  rw [← he]
  exact Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨_, subset_closure hu, rfl⟩)

theorem carrier_supported (p : Problem) (hp : Valid p) {f : Hilbert p}
    (hf : f ∈ labelledCarrier p) : Supported (Operators.torusLaw p.N p.M) p.domain f := by
  have hle : labelledCarrier p ≤ (MGX119.outside p hp.2.1).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (MGX119.outside p hp.2.1).isClosed_ker
    apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    exact (MGX119.outside_eq_zero_iff p hp.2.1 _).mpr (MGX039.scalar_supported p hp u hu)
  exact (MGX119.outside_eq_zero_iff p hp.2.1 _).mp (hle hf)

theorem cutoff_orthogonal_zero (p : Problem) {y : Hilbert p}
    (ho : y ∈ (labelledCarrier p)ᗮ) (η : OAI.HardSphere.SmoothMultiplier p.N p.M)
    (hηsupp : tsupport η.toFun ⊆ p.domain)
    (hη : MemLp η.toFun ∞ (Operators.torusLaw p.N p.M)) :
    OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y = 0 := by
  letI := MGX119.torusLaw_finite p
  apply (MGX119.smooth_named_dense p).eq_zero_of_inner_left ℂ
  intro g
  change inner ℂ (OAI.L2Multiplier.clm (fun X => star (η.toFun X)) hη.star y)
    (ContinuousMap.toLp 2 (Operators.torusLaw p.N p.M) ℂ (g : C(State p, ℂ))) = 0
  refine (OAI.L2Multiplier.inner_clm_right η.toFun hη y
    (ContinuousMap.toLp 2 (Operators.torusLaw p.N p.M) ℂ (g : C(State p, ℂ)))).symm.trans ?_
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift p.N => (η.toFun * (g.val : State p → ℂ))
        (Operators.project p.N p.M Y)) := η.smooth.mul g.property
  have hm := MGX042.smooth_memLp hs
  have he : OAI.L2Multiplier.clm η.toFun hη
      (ContinuousMap.toLp 2 (Operators.torusLaw p.N p.M) ℂ (g : C(State p, ℂ))) =
      hm.toLp (η.toFun * (g.val : State p → ℂ)) := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm η.toFun hη
      (ContinuousMap.toLp 2 (Operators.torusLaw p.N p.M) ℂ (g : C(State p, ℂ))),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (Operators.torusLaw p.N p.M)
        (g : C(State p, ℂ)), hm.coeFn_toLp] with X h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [he]
  exact (Submodule.mem_orthogonal' _ _).mp ho _
    (test_mem_carrier p ⟨hs, HasCompactSupport.of_compactSpace _,
      tsupport_mul_subset_left.trans hηsupp⟩ hm)

theorem supported_orthogonal_zero (p : Problem) (hp : Valid p) {y : Hilbert p}
    (hy : Supported (Operators.torusLaw p.N p.M) p.domain y)
    (ho : y ∈ (labelledCarrier p)ᗮ) : y = 0 := by
  have hclosed (K : Set (State p)) (hK : IsClosed K) (hKU : K ⊆ p.domain) :
      ∀ᵐ X ∂Operators.torusLaw p.N p.M, X ∈ K → y X = 0 := by
    letI := MGX119.torusLaw_finite p
    obtain ⟨η, hη1, hηsupp⟩ := OAI.HardSphere.exists_smooth_cutoff p.N p.M hK hp.2.1 hKU
    have hη : MemLp η.toFun ∞ (Operators.torusLaw p.N p.M) :=
      (OAI.HardSphere.continuous_of_continuous_lift η.smooth.continuous).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hz := cutoff_orthogonal_zero p ho η hηsupp hη
    filter_upwards [OAI.L2Multiplier.coe_clm (fun X => star (η.toFun X)) hη.star y,
      Lp.coeFn_zero ℂ 2 (Operators.torusLaw p.N p.M)] with X hX h0
    rw [hz, h0] at hX
    intro hXK
    simpa only [hη1 hXK, Pi.one_apply, star_one, one_mul, Pi.zero_apply] using hX.symm
  obtain ⟨V, hV, hcover⟩ := isGδ_iff_eq_iInter_nat.mp hp.2.1.isClosed_compl.isGδ
  have hsub : ∀ n, (V n)ᶜ ⊆ p.domain := by
    intro n X hX
    by_contra hnot
    have hx : X ∈ p.domainᶜ := hnot
    rw [hcover] at hx
    exact hX (Set.mem_iInter.mp hx n)
  have hzero := fun n => hclosed (V n)ᶜ (hV n).isClosed_compl (hsub n)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hzero, hy,
    Lp.coeFn_zero ℂ 2 (Operators.torusLaw p.N p.M)] with X hX hout h0
  rw [h0]
  by_cases hx : X ∈ p.domain
  · have hn : X ∉ ⋂ n, V n := by simpa only [← hcover, mem_compl_iff, not_not] using hx
    simp only [mem_iInter, not_forall] at hn
    obtain ⟨n, hn⟩ := hn
    exact hX n hn
  · exact hout hx

theorem carrier_eq_supported (p : Problem) (hp : Valid p) :
    labelledCarrier p = (MGX119.outside p hp.2.1).ker := by
  apply le_antisymm
  · intro f hf
    exact (MGX119.outside_eq_zero_iff p hp.2.1 f).mpr (carrier_supported p hp hf)
  · intro f hf
    have hs := (MGX119.outside_eq_zero_iff p hp.2.1 f).mp hf
    letI : CompleteSpace (labelledCarrier p) :=
      (Submodule.isClosed_topologicalClosure _).completeSpace_coe
    obtain ⟨v, hv, w, hw, he⟩ := (labelledCarrier p).exists_add_mem_mem_orthogonal f
    have hws : Supported (Operators.torusLaw p.N p.M) p.domain w := by
      have hwf : w = f - v := by rw [he]; simp
      rw [hwf]
      filter_upwards [hs, carrier_supported p hp hv, Lp.coeFn_sub f v] with X hX hvX heX
      intro hout
      exact heX.trans (by simp only [Pi.sub_apply, hX hout, hvX hout, sub_self])
    have hw0 := supported_orthogonal_zero p hp hws hw
    rw [hw0, add_zero] at he
    exact he.symm ▸ hv

end SFLean.Full.Contrib.CC01.Rot
