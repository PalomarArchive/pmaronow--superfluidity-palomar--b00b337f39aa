module

public import SFLean.Imports.Skeleton.Ch09

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Skeleton

/-- Lemma 10.3 (`lem:stiff-dilation`): nonemptiness, free energy, and fraction under dilation. -/
def LemStiffDilationStatement (W : World) : Prop :=
  ∀ (N : ℕ) (L a s T : ℝ), 0 < N → 0 < L → 0 < a → 0 < s → 0 < T →
    (W.cfg .torus N L a ↔ W.cfg .torus N (L / s) (a / s)) ∧
    (W.cfg .torus N L a →
      (∀ θ : ℝ, (W.bose .torus N L a T).freeEnergy θ =
        s⁻¹ ^ 2 * (W.bose .torus N (L / s) (a / s) (s ^ 2 * T)).freeEnergy θ) ∧
      (W.bose .torus N L a T).fs =
        (W.bose .torus N (L / s) (a / s) (s ^ 2 * T)).fs)

/-- Lemma 10.2 (`lem:stiff-gain`): selected full-slab winding-change identity.
Reading: every exposed-space value is tested only conditionally on permittedMove,
which includes the displayed endpoint pairing, source/target permitted paths,
cyclic labeling, and unchanged exterior paths. No move at an unattained junk
value is asserted. The identity is deterministic for every such tuple of paths. -/
def LemStiffGainStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (q : ScaledParams), Standing W sc .torus q → 2000 ≤ q.K →
    let S := W.slab sc .torus q
    S.ForEveryE fun E => ∀ (a : ℕ) (x y : S.State) (γ : (S.routes .winding).Route),
      S.permittedMove .winding E a x y γ →
        S.stateWinding y - S.stateWinding x = (S.routes .winding).homology γ

/-- Propositions 3.17 and 9.5, Sections 10.1 and 11.3 (`prop:id-slabs`, `prop:slab-law`):
selected marked-law identification and L2 transfer for the geometry's observable.
Kernel-dependent conclusions require the constructed lift. Inverse measurable
identification is not asserted here; it remains part of the physical realization. -/
def LCMarkedStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → ScaledValid d q →
    0 < q.α → W.cfg d q.N q.K (q.r d) → q.t ∈ Set.Ioc 0 1 → q.δ < q.β →
    let S := W.slab sc d q
    IsProbabilityMeasure S.μm ∧ Measurable S.markedState ∧ S.μm.map S.markedState = S.μ ∧
    let o := d.observable
    ∀ n : R3, ‖n‖ = 1 → MemLp (S.phi o n) 2 S.μm ∧
      (∀ mst : ℕ, S.ConstructedSurgery o q.m mst → S.chiSqM S.μm (S.Qm o mst) = S.chiSq S.μ (S.Q o mst) ∧
      (S.Regular o mst → ProbabilityTheory.IsMarkovKernel (S.Qm o mst) ∧
        S.μm.bind (S.Qm o mst) ≪ S.μm ∧
        MemLp (fun x => ((S.μm.bind (S.Qm o mst)).rnDeriv S.μm x).toReal) 2 S.μm))

/-- Proof of Proposition 10.1 (`prop:stiff-scaled`): LC-10.1, averaging pointwise winding gains.
The gain lemma and the accepted route homology bound are premises, not concealed conclusions.
-/
def LCStiffGainStatement (W : World) : Prop :=
  LemStiffGainStatement W →
  ∀ (sc : Spatial) (q : ScaledParams), Standing W sc .torus q → 2000 ≤ q.K →
    let S := W.slab sc .torus q
    ∀ (M mst : ℕ), S.IsMatchingSystem q.m M mst → S.Regular .winding mst →
      S.ConstructedSurgery .winding q.m mst →
      (∀ (B : Set S.Cell) (Γ : (S.routes .winding).Skeleton) (γ : (S.routes .winding).Route),
        (S.routes .winding).router B Γ = some γ → 1 ≤ (S.routes .winding).hom1 γ) →
      ∀ a ∈ Finset.Icc 1 q.m,
        S.acceptance .winding mst S.μ a ≤ S.groupGain .winding mst e1 S.μm a

end SFLean.Skeleton
