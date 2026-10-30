module

public import SFLean.W.THW008.PureSlice

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW008

theorem labelled_slice_core {g : Geometry} {r : ℝ} {i k : ℕ}
    {u : Jet g (i+k)} (hu : u ∈ smoothCore g r (i+k) univ false) :
    ∀ᵐ Y ∂configLaw g k, jetSlice g i k u Y ∈ smoothCore g r i univ false := by
  obtain ⟨f, hsm, hp, hc, hs, _, hf, hd, rfl⟩ := hu
  have hdall := ae_all_iff.mpr (fun p : Direction i =>
    scalarSlice_representative g i k
      (derivative (i+k) f (Fin.castAdd k p.1,p.2)) (hd (Fin.castAdd k p.1,p.2)))
  filter_upwards [scalarSlice_representative g i k f hf, hdall] with Y hY hD
  have hdY (p : Direction i) :
      MemLp (derivative i (fun X => f (Fin.append X Y)) p) 2 (configLaw g i) := by
    rw [derivative_append hsm]
    exact (hD p).1
  have heq : jetSlice g i k
      (hf.toLp f, fun p => (hd p).toLp (derivative (i+k) f p)) Y =
      (hY.1.toLp (fun X => f (Fin.append X Y)),
        fun p => (hdY p).toLp (derivative i (fun X => f (Fin.append X Y)) p)) := by
    apply Prod.ext
    · apply Lp.ext
      exact Filter.EventuallyEq.trans hY.2 (MemLp.coeFn_toLp hY.1).symm
    · funext p
      apply Lp.ext
      filter_upwards [(hD p).2, (hdY p).coeFn_toLp] with X h1 h2
      exact h1.trans (by rw [h2, derivative_append hsm])
  rw [heq]
  refine ⟨fun X => f (Fin.append X Y), hsm.comp (contDiff_append_left i k Y),
    periodic_append hp Y, ?_, ?_, by simp, hY.1, hdY, rfl⟩
  · cases g with
    | torus L => trivial
    | container U => exact hc.comp_isClosedEmbedding (isClosedEmbedding_append_left i k Y)
  · intro X hX
    exact allowed_append_left (hs (tsupport_comp_subset_preimage f
      ((Fin.continuous_append i k).comp (continuous_id.prodMk continuous_const)) hX))

theorem labelled_slice_domain {g : Geometry} {r : ℝ} {i k : ℕ}
    {u : Jet g (i+k)} (hu : u ∈ formDomain g r (i+k) univ false) :
    ∀ᵐ Y ∂configLaw g k, jetSlice g i k u Y ∈ formDomain g r i univ false := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp hu
  obtain ⟨ns, _, hconv⟩ := jetSlice_subsequence g i k hlim
  have hall := ae_all_iff.mpr (fun n => labelled_slice_core (hv (ns n)))
  filter_upwards [hconv, hall] with Y hY hcore
  exact isClosed_closure.mem_of_tendsto hY
    (Eventually.of_forall fun n => subset_closure (hcore n))

end SFLean.Full.W.DEDUP07
