module

public import SFLean.W.MGX078.TestL2

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX078
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem R04TestTransportStatement_holds : SFLean.Full.Magnetic.R04TestTransportStatement := by
  intro _ hlaws p hp E F hEF
  apply Set.Subset.antisymm
  · rintro _ ⟨u, ⟨f, hsmooth, hcompact, hs, hf, hgrad, rfl⟩, rfl⟩
    have hg := descend_memLp hlaws p hp hf hs
    have hggrad := descend_derivative_memLp hlaws p hp hcompact hs hgrad
    exact ⟨descend p.N p.M f, descend_smooth p hsmooth hcompact hs,
      descend_compactSupport p.N p.M hcompact, descend_support_domain p hcompact hs,
      hg, hggrad, transport_testJet hlaws p hp E F hEF hcompact hs hf hgrad hg hggrad⟩
  · rintro u ⟨g, hsmooth, hcompact, hs, hg, hggrad, rfl⟩
    have hfsmooth := ascend_smooth p hp hsmooth hcompact hs
    have hfcompact := ascend_compactSupport p hp hcompact hs
    have hfs := ascend_support_domain p hp hcompact hs
    obtain ⟨hf, hgrad⟩ := ambient_test_memLp p.N hfsmooth hfcompact
    refine ⟨Operators.makeJet (hf.toLp (ascend p g))
      (fun d => (hgrad d).toLp (Operators.ambientDerivative p.N (ascend p g) d)),
      ⟨ascend p g, hfsmooth, hfcompact, hfs, hf, hgrad, rfl⟩, ?_⟩
    have hdesc := descend_ascend p hp hs
    have hd := descend_memLp hlaws p hp hf hfs
    have hdgrad := descend_derivative_memLp hlaws p hp hfcompact hfs hgrad
    have he := transport_testJet hlaws p hp E F hEF hfcompact hfs hf hgrad hd hdgrad
    simpa only [hdesc] using he

end SFLean.Full.W.MGX078
