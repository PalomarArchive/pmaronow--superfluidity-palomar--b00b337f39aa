module

public import SFLean.W.F2MAG001.Transport

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG001
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem container_smoothJets_image (hlaws : R02NamedLawsStatement)
    (g : Gas) (M : Length) (offset center field : R3) (mode : Bool) (b R : ℝ)
    (hp : Valid (embeddedProblem g M offset center field mode b R))
    (he : ContainerCellEmbedding g M offset)
    (E : Operators.ContainerL2 g.N →L[ℂ] Operators.TorusL2 g.N M)
    (F : Operators.TorusL2 g.N M →L[ℂ] Operators.ContainerL2 g.N)
    (hEF : ContainerChartMaps g (embeddedProblem g M offset center field mode b R)
      offset rfl E F) :
    containerJetTransport g (embeddedProblem g M offset center field mode b R) rfl E ''
      Operators.containerSmoothJets g.N (container g) g.exclusion =
        symSmoothJets (embeddedProblem g M offset center field mode b R) := by
  ext u
  constructor
  · rintro ⟨v, ⟨f, hf, hc, hs, hy, hfl, hdl, rfl⟩, rfl⟩
    let q := forwardPhysical g M offset f
    have ht := forwardPhysical_test g M offset center field mode b R he hf hc hs
    have hq : MemLp q 2 (Operators.torusLaw g.N M) := torus_memLp ht.1
    have hqd : ∀ d, MemLp (Operators.torusDerivative g.N M q d) 2
        (Operators.torusLaw g.N M) := torus_derivative_memLp ht.1
    refine ⟨q, ht, forwardPhysical_symmetric g M offset hy, hq, hqd, ?_⟩
    rw [testJet_eq (p := embeddedProblem g M offset center field mode b R) hq hqd]
    apply PiLp.ext
    intro d
    cases d with
    | none =>
      change E (hfl.toLp f) = hq.toLp q
      exact container_toLp hlaws g M offset center field mode b R E F hEF hfl hq
        (fun _ _ => rfl)
        (fun X hX => image_eq_zero_of_notMem_tsupport (fun h => hX (ht.2.2 h)))
    | some d =>
      change E ((hdl d).toLp (Operators.ambientDerivative g.N f d)) =
        (hqd d).toLp (Operators.torusDerivative g.N M q d)
      exact container_toLp hlaws g M offset center field mode b R E F hEF (hdl d) (hqd d)
        (forwardPhysical_derivative g M offset center field mode b R hp hf d)
        (fun X hX => image_eq_zero_of_notMem_tsupport
          (fun h => hX (ht.2.2 (torusDerivative_support q d h))))
  · rintro ⟨q, ht, hy, hq, hqd, rfl⟩
    let f := reversePhysical g M offset q
    have hfs := reversePhysical_smooth g M offset center field mode b R hp ht
    have hfc := reversePhysical_compact g M offset center field mode b R hp ht
    have hfa := reversePhysical_supported g M offset center field mode b R hp he ht
    have hfy := reversePhysical_symmetric g M offset hy
    have hfl : MemLp f 2 (Operators.ambientLaw g.N) := ambient_memLp hfs.continuous hfc
    have hfd : ∀ d, MemLp (Operators.ambientDerivative g.N f d) 2
        (Operators.ambientLaw g.N) := ambient_derivative_memLp hfs hfc
    refine ⟨Operators.makeJet (hfl.toLp f)
      (fun d => (hfd d).toLp (Operators.ambientDerivative g.N f d)),
      ⟨f, hfs, hfc, hfa, hfy, hfl, hfd, rfl⟩, ?_⟩
    rw [testJet_eq (p := embeddedProblem g M offset center field mode b R) hq hqd]
    apply PiLp.ext
    intro d
    cases d with
    | none =>
      change E (hfl.toLp f) = hq.toLp q
      exact container_toLp hlaws g M offset center field mode b R E F hEF hfl hq
        (fun X hX => (reversePhysical_at g M offset center field mode b R hp q X hX).symm)
        (fun X hX => image_eq_zero_of_notMem_tsupport (fun h => hX (ht.2.2 h)))
    | some d =>
      change E ((hfd d).toLp (Operators.ambientDerivative g.N f d)) =
        (hqd d).toLp (Operators.torusDerivative g.N M q d)
      exact container_toLp hlaws g M offset center field mode b R E F hEF (hfd d) (hqd d)
        (fun X hX => (reversePhysical_derivative g M offset center field mode b R hp ht d X hX).symm)
        (fun X hX => image_eq_zero_of_notMem_tsupport
          (fun h => hX (ht.2.2 (torusDerivative_support q d h))))

theorem N19ContainerTestsStatementV2_holds :
    SFLean.Full.Fix2.MAG.N19ContainerTestsStatementV2 := by
  intro _ hlaws hR0 g _ M offset center field mode b R p hp he
  obtain ⟨E, F, hEF⟩ := containerChartMaps_exists hlaws hR0
    g M offset center field mode b R hp he
  exact ⟨E, F, hEF,
    container_smoothJets_image hlaws g M offset center field mode b R hp he E F hEF⟩

end SFLean.Full.W.F2MAG001
