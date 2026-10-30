module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Skeleton

/-- Proposition 5.6 (`prop:var-one-slab`), selected positive-divergence form: winding
on the torus and area in a container, with the actual marked law. The explicit L2
premises spell out the integrability supplied by the printed slab construction.
They remain obligations of its realization; no other geometry/observable pair is asserted. -/
def PropVarOneSlabStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → ScaledValid d q →
    0 < q.α → W.cfg d q.N q.K (q.r d) → 0 < q.δ → q.δ < q.β →
    let S := W.slab sc d q
    let B := W.bose d q.N q.K (q.r d) q.T
    IsProbabilityMeasure S.μm →
    let o := d.observable
    ∀ n : R3, ‖n‖ = 1 →
      MemLp (S.phi o n) 2 S.μm →
      ∀ Q : ProbabilityTheory.Kernel S.Marked S.Marked,
        ProbabilityTheory.IsMarkovKernel Q → S.preservesCuts Q →
        S.μm.bind Q ≪ S.μm →
        MemLp (fun x => ((S.μm.bind Q).rnDeriv S.μm x).toReal) 2 S.μm →
        ∀ g h : ℝ, 0 < g → g ≤ S.gain o n S.μm Q → 0 < h →
          S.chiSqM S.μm Q ≤ ENNReal.ofReal h →
          (q.nbeta : ℝ) * g ^ 2 / h ≤ B.variance o B.μ n

/-- Lemma 5.2(2) and Definition 7.5 (`lem:var-hcr`, `def:surgery-move`): selected
averaged-group gain identity. Probability, Markov, absolute continuity, and L2
likelihood premises name the marked law used by the conclusion. The centered
density formula, HCR bound and zero-divergence clause are outside this projection. -/
def LemVarGainStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams) (o : Observable) (n : R3) (mst : ℕ),
    let S := W.slab sc d q
    1 ≤ q.m → S.ConstructedSurgery o q.m mst → IsProbabilityMeasure S.μm →
    ProbabilityTheory.IsMarkovKernel (S.Qm o mst) → S.μm.bind (S.Qm o mst) ≪ S.μm →
    MemLp (S.phi o n) 2 S.μm →
    MemLp (fun x => ((S.μm.bind (S.Qm o mst)).rnDeriv S.μm x).toReal) 2 S.μm →
      (∀ a ∈ Finset.Icc 1 q.m, S.groupGainIntegrable o mst n a) ∧
      S.gain o n S.μm (S.Qm o mst) =
        (1 / (q.m : ℝ)) * ∑ a ∈ Finset.Icc 1 q.m, S.groupGain o mst n S.μm a

end SFLean.Skeleton
