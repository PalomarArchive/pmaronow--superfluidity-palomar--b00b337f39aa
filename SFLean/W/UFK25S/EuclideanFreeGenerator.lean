module

public import SFLean.W.UFK25S.GeneratorPairing
public import SFLean.Full.Contrib.UFK.ZeroIdentification

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK25S

theorem EuclideanFreeGeneratorStatement_holds :
    SFLean.Full.Contrib.UFK.EuclideanFreeGeneratorStatement := by
  intro ι _ _ G hG hb v hv u
  have hvfi := scalar_integrable hG hb v
  have hufi := scalar_integrable hG hb u
  rcases hv with ⟨f, hf, hc, _hs, hfm, hdfm, hv⟩
  have hsc : scalar (v : HFKA02.Jet ι) = hfm.toLp f := by rw [hv]; rfl
  have hfli : Integrable f (euclideanLaw ι) := by
    have hfi : Integrable (hfm.toLp f : Euclidean ι → ℂ) (euclideanLaw ι) := by
      simpa only [hsc] using hvfi
    exact hfi.congr hfm.coeFn_toLp
  refine ⟨fun n => free_pair_integrable _ _ _ hvfi hufi, ?_⟩
  have hkin := smooth_kinetic_pairing ι G f hf hc hfm hdfm
    (u : HFKA02.Jet ι) u.property
  rw [← hv] at hkin
  have hlim := smooth_generator_pairing_limit f hf hc (scalar (u : HFKA02.Jet ι)) hufi
  rw [← hkin] at hlim
  have hcoef (n : ℕ) : SFLean.Full.Contrib.UFK.freeGeneratorCoefficient G v u n =
      ∫ x, star ((bufferTime n)⁻¹ • (f x - freeAverage ι (bufferTime n) f x)) *
        scalar (u : HFKA02.Jet ι) x ∂euclideanLaw ι := by
    unfold SFLean.Full.Contrib.UFK.freeGeneratorCoefficient
    rw [hsc]
    exact free_coefficient_eq_integral ⟨bufferTime n, HFKA01.bufferTime_pos n⟩
      f hf hc hfm hfli (scalar (u : HFKA02.Jet ι)) hufi
  exact hlim.congr' (Eventually.of_forall fun n => (hcoef n).symm)

end SFLean.Full.W.UFK25S
