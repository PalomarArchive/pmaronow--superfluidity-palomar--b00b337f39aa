module

public import SFLean.W.UFK07S.Smooth
public import SFLean.W.HFKA05.Forms
public import Mathlib.Topology.Separation.GDelta

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP SFLean.Full.Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Length}

def supportedSubmodule (G : Set (Periodic ι L)) : Submodule ℂ (PeriodicL2 ι L) where
  carrier := {f | ∀ᵐ x ∂periodicLaw ι L, x ∉ G → f x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (periodicLaw ι L)] with x hx using fun _ => hx
  add_mem' := by
    intro f g hf hg
    filter_upwards [hf, hg, Lp.coeFn_add f g] with x hx hy hz
    intro h
    simp only [hz, Pi.add_apply, hx h, hy h, add_zero]
  smul_mem' := by
    intro c f hf
    filter_upwards [hf, Lp.coeFn_smul c f] with x hx hy
    intro h
    simp only [hy, Pi.smul_apply, hx h, smul_zero]

theorem supported_closed {G : Set (Periodic ι L)} (hG : MeasurableSet G) :
    IsClosed (supportedSubmodule G : Set (PeriodicL2 ι L)) := by
  let R : PeriodicL2 ι L →L[ℝ] Lp ℂ 2 ((periodicLaw ι L).restrict Gᶜ) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa using Measure.restrict_le_self)
  have hR (f : PeriodicL2 ι L) : R f = 0 ↔
      ∀ᵐ x ∂periodicLaw ι L, x ∉ G → f x = 0 := by
    have hc := Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (show (periodicLaw ι L).restrict Gᶜ ≤ 1 • periodicLaw ι L by
        simpa using Measure.restrict_le_self) f
    change R f = 0 ↔ ∀ᵐ x ∂periodicLaw ι L, x ∈ Gᶜ → f x = 0
    rw [← ae_restrict_iff' hG.compl]
    constructor
    · intro h
      have hz := Lp.coeFn_zero ℂ 2 ((periodicLaw ι L).restrict Gᶜ)
      rw [← h] at hz
      exact hc.symm.trans hz
    · intro h
      exact Lp.ext (hc.trans (Filter.EventuallyEq.trans h (Lp.coeFn_zero ℂ 2 _).symm))
  have he : (supportedSubmodule G : Set (PeriodicL2 ι L)) = {f | R f = 0} := by
    ext f
    exact (hR f).symm
  rw [he]
  exact isClosed_eq R.continuous continuous_const

theorem scalar_supported {G : Set (Periodic ι L)} (hG : IsOpen G)
    {u : FormJet (PeriodicL2 ι L) ι} (hu : u ∈ periodicFormDomain ι L G) :
    scalar u ∈ supportedSubmodule G := by
  have hc : Continuous (scalar : FormJet (PeriodicL2 ι L) ι → PeriodicL2 ι L) :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).continuous
  apply closure_minimal ?_ ((supported_closed hG.measurableSet).preimage hc) hu
  rintro _ ⟨f, _, _, hs, hf, _, rfl⟩
  filter_upwards [hf.coeFn_toLp] with x hx
  intro h
  rw [show scalar (makeJet (hf.toLp f) _) x = hf.toLp f x from rfl, hx]
  exact image_eq_zero_of_notMem_tsupport (fun hx => h (hs hx))

theorem carrier_le_supported {G : Set (Periodic ι L)} (hG : IsOpen G) :
    physicalSpace (periodicFormDomain ι L G) ≤ supportedSubmodule G := by
  apply Submodule.topologicalClosure_minimal _ _ (supported_closed hG.measurableSet)
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  exact scalar_supported hG hu

theorem cutoff_orthogonal_zero {G : Set (Periodic ι L)} {y : PeriodicL2 ι L}
    (ho : y ∈ (physicalSpace (periodicFormDomain ι L G))ᗮ)
    {η : Periodic ι L → ℂ}
    (hηs : ContDiff ℝ ∞ (fun x : ι → ℝ => η (periodicProject ι L x)))
    (hηsupp : tsupport η ⊆ G) (hη : MemLp η ∞ (periodicLaw ι L)) :
    OAI.L2Multiplier.clm (fun x => star (η x)) hη.star y = 0 := by
  letI := HFKA06.periodicLaw_finite ι L
  apply (smooth_L2_dense ι L).eq_zero_of_inner_left ℂ
  intro g
  change inner ℂ (OAI.L2Multiplier.clm (fun x => star (η x)) hη.star y)
    (ContinuousMap.toLp 2 (periodicLaw ι L) ℂ (g : C(Periodic ι L, ℂ))) = 0
  refine (OAI.L2Multiplier.inner_clm_right η hη y
    (ContinuousMap.toLp 2 (periodicLaw ι L) ℂ (g : C(Periodic ι L, ℂ)))).symm.trans ?_
  have hs : ContDiff ℝ ∞ (fun x : ι → ℝ =>
      (η * (g.val : Periodic ι L → ℂ)) (periodicProject ι L x)) := hηs.mul g.property
  have hm : MemLp (η * (g.val : Periodic ι L → ℂ)) 2 (periodicLaw ι L) :=
    (continuous_of_lift hs.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : OAI.L2Multiplier.clm η hη
      (ContinuousMap.toLp 2 (periodicLaw ι L) ℂ (g : C(Periodic ι L, ℂ))) =
      hm.toLp (η * (g.val : Periodic ι L → ℂ)) := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm η hη
      (ContinuousMap.toLp 2 (periodicLaw ι L) ℂ (g : C(Periodic ι L, ℂ))),
      ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (periodicLaw ι L)
        (g : C(Periodic ι L, ℂ)), hm.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [he]
  exact (Submodule.mem_orthogonal' _ y).mp ho _
    (smooth_scalar_mem hs (tsupport_mul_subset_left.trans hηsupp) hm)

theorem orthogonal_zero_on_closed {G : Set (Periodic ι L)} (hG : IsOpen G)
    {y : PeriodicL2 ι L} (ho : y ∈ (physicalSpace (periodicFormDomain ι L G))ᗮ)
    {K : Set (Periodic ι L)} (hK : IsClosed K) (hKG : K ⊆ G) :
    ∀ᵐ x ∂periodicLaw ι L, x ∈ K → y x = 0 := by
  letI := HFKA06.periodicLaw_finite ι L
  obtain ⟨η, hηs, hη1, hηsupp⟩ := exists_smooth_cutoff ι L hK hG hKG
  have hη : MemLp η ∞ (periodicLaw ι L) :=
    (continuous_of_lift hηs.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz := cutoff_orthogonal_zero ho hηs hηsupp hη
  filter_upwards [OAI.L2Multiplier.coe_clm (fun x => star (η x)) hη.star y,
    Lp.coeFn_zero ℂ 2 (periodicLaw ι L)] with x hx h0
  rw [hz, h0] at hx
  intro hxK
  simpa only [hη1 hxK, Pi.one_apply, star_one, one_mul, Pi.zero_apply] using hx.symm

theorem supported_orthogonal_zero {G : Set (Periodic ι L)} (hG : IsOpen G)
    {y : PeriodicL2 ι L} (hy : y ∈ supportedSubmodule G)
    (ho : y ∈ (physicalSpace (periodicFormDomain ι L G))ᗮ) : y = 0 := by
  obtain ⟨V, hV, hcover⟩ := isGδ_iff_eq_iInter_nat.mp hG.isClosed_compl.isGδ
  have hsub : ∀ n, (V n)ᶜ ⊆ G := by
    intro n x hx
    by_contra hnot
    have hh : x ∈ Gᶜ := hnot
    rw [hcover] at hh
    exact hx (Set.mem_iInter.mp hh n)
  have hzero : ∀ n, ∀ᵐ x ∂periodicLaw ι L, x ∈ (V n)ᶜ → y x = 0 := fun n =>
    orthogonal_zero_on_closed hG ho (hV n).isClosed_compl (hsub n)
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hzero, hy, Lp.coeFn_zero ℂ 2 (periodicLaw ι L)]
    with x hx hout h0
  rw [h0]
  by_cases hxG : x ∈ G
  · have hn : x ∉ ⋂ n, V n := by
      simpa only [← hcover, mem_compl_iff, not_not] using hxG
    simp only [mem_iInter, not_forall] at hn
    obtain ⟨n, hn⟩ := hn
    exact hx n hn
  · exact hout hxG

theorem carrier_eq_supported {G : Set (Periodic ι L)} (hG : IsOpen G) :
    physicalSpace (periodicFormDomain ι L G) = supportedSubmodule G := by
  apply le_antisymm (carrier_le_supported hG)
  intro f hf
  let K := physicalSpace (periodicFormDomain ι L G)
  letI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨v, hv, w, hw, he⟩ := K.exists_add_mem_mem_orthogonal f
  have hvp := carrier_le_supported hG hv
  have hwp : w ∈ supportedSubmodule G := by
    have hp := (supportedSubmodule G).sub_mem hf hvp
    have hwf : w = f-v := by rw [he]; simp
    rwa [hwf]
  have hw0 := supported_orthogonal_zero hG hwp hw
  rw [hw0, add_zero] at he
  exact he.symm ▸ hv

end SFLean.Full.W.UFK07S
