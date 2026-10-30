module

public import SFLean.Statements.Skeleton.Model

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace SFLean.Skeleton

/-- Definition 7.1 (`def:surgery-system`): count of accessible rows at a cell. -/
def SlabModel.accessibleCount (S : SlabModel) (a : ℕ) (x : S.State) (v : S.Cell) : ℕ := by
  classical
  let E := S.stateExposed x
  exact ((S.rows E).filter fun i =>
    S.anchor E i = v ∧ S.group E i = a ∧ S.accessible E i (S.matching x i) = true).card
/-- Definition 7.1 (`def:surgery-system`): the vulnerable cells of one group. -/
def SlabModel.vulnerable (S : SlabModel) (mst a : ℕ) (x : S.State) : Set S.Cell :=
  {v | v ∈ S.active ∧ S.accessibleCount a x v < mst + 2}
/-- Definition 7.1 (`def:surgery-system`): the bad cells of one group. -/
def SlabModel.bad (S : SlabModel) (mst a : ℕ) (x : S.State) : Set S.Cell :=
  {v | v ∈ S.active ∧ S.accessibleCount a x v < mst}
/-- Definition 7.2 (`def:surgery-hypotheses`): all exposed values. -/
def SlabModel.ForEveryE (S : SlabModel) (Q : S.Exp → Prop) : Prop := ∀ E, Q E
/-- Lemma 9.9 (`lem:slab-insertion`): every attained exposed value. -/
def SlabModel.ForAttainedE (S : SlabModel) (Q : S.Exp → Prop) : Prop :=
  ∀ s : S.Sample, Q (S.exposed s)
/-- Definition 7.2 (`def:surgery-hypotheses`): almost every exposed value under nu. -/
def SlabModel.ForNuAeE (S : SlabModel) (Q : S.Exp → Prop) : Prop := ∀ᵐ E ∂S.ν, Q E

/-- Equation (8.9) (`eq:thermal-joint`): unconditional certificate bound for active cells.
The law is an explicit argument, so purified and ordinary bounds are distinct.
-/
def SlabModel.JointBound (S : SlabModel) (P : Measure S.Sample) (H₁ p₁ : ℝ) : Prop :=
  ∀ A : Finset S.Cell, A ⊆ S.active →
    P {s | ∀ v ∈ A, ¬ S.certificate H₁ v s} ≤ ENNReal.ofReal (p₁ ^ A.card)

/-- Definition 7.2 (H4) (`def:surgery-hypotheses`): the bound under the matching law. -/
def SlabModel.H4 (S : SlabModel) (m mst : ℕ) (p : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 m, ∀ F : Finset S.Cell,
    S.μ {x | (F : Set S.Cell) ⊆ S.vulnerable mst a x} ≤ ENNReal.ofReal (p ^ F.card)
/-- Definition 7.2 (H4+) (`def:surgery-hypotheses`): two distinct groups under that law. -/
def SlabModel.H4plus (S : SlabModel) (m mst : ℕ) (px : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a ≠ b → ∀ F : Finset S.Cell,
    S.μ {x | (F : Set S.Cell) ⊆ S.vulnerable mst a x ∪ S.vulnerable mst b x} ≤
      ENNReal.ofReal (px ^ F.card)

/-- Definition 7.1 (`def:surgery-system`): explicit Borel spaces and measurable
maps in the matching-system contract. The remaining finite product data are matchingData. -/
def SlabModel.MeasurableMatchingData (S : SlabModel) : Prop :=
  StandardBorelSpace S.Exp ∧ StandardBorelSpace S.State ∧ StandardBorelSpace S.Path ∧
  Measurable S.exposed ∧ Measurable S.state ∧ Measurable S.stateExposed ∧
  Measurable S.markedState ∧ ProbabilityTheory.IsMarkovKernel S.μE

/-- Definition 7.1 (`def:surgery-system`): matching data, counts, and disintegration.
Reading: the fiber product formula and its measurability are matchingData.
-/
def SlabModel.IsMatchingSystem (S : SlabModel) (m M mst : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ M ∧ 4 ≤ mst ∧ S.MeasurableMatchingData ∧ S.matchingData m M ∧
  IsProbabilityMeasure S.ν ∧ IsProbabilityMeasure S.μ ∧ S.μ = S.ν.bind S.μE

/-- Definition 7.2 (`def:surgery-hypotheses`): all numerical and law hypotheses (H1)–(H4+). -/
def SlabModel.H14 (S : SlabModel) (m M mst : ℕ) (zm zp ηglob η₁ p px : ℝ) : Prop :=
  S.IsMatchingSystem m M mst ∧ 0 < zm ∧ zm ≤ zp ∧
  ηglob ∈ Set.Icc 0 (1 / 2) ∧ 0 ≤ η₁ ∧ p ∈ Set.Icc 0 1 ∧ px ∈ Set.Icc 0 1 ∧
  S.ForNuAeE (S.H1at 123 (Cint * m * M)) ∧ S.ForNuAeE (S.H2at zm zp) ∧
  S.ForNuAeE (S.H3at ηglob) ∧ S.ForNuAeE (S.H31at η₁) ∧
  S.H4 m mst p ∧ S.H4plus m mst px

/-- Corollary 9.12 (`cor:slab-system`): matching system conclusion with the named laws. -/
def SlabModel.SlabSystemHolds (S : SlabModel) (m M mst : ℕ)
    (zm zp ηglob η₁ p px : ℝ) : Prop :=
  S.P.map S.exposed = S.ν ∧ S.P.map S.state = S.μ ∧
  S.H14 m M mst zm zp ηglob η₁ p px

/-- Theorem 7.14 (`thm:surgery`): absolute continuity and square integrable density. -/
def SlabModel.Regular (S : SlabModel) (o : Observable) (mst : ℕ) : Prop :=
  IsProbabilityMeasure S.μ ∧ ProbabilityTheory.IsMarkovKernel (S.Q o mst) ∧
  S.μ.bind (S.Q o mst) ≪ S.μ ∧
  MemLp (fun x => ((S.μ.bind (S.Q o mst)).rnDeriv S.μ x).toReal) 2 S.μ

/-- Lemma 5.2 and Proposition 5.6 (`lem:var-hcr`, `prop:var-one-slab`):
regularity under the actual marked law and its marked transition. -/
def SlabModel.MarkedRegular (S : SlabModel) (o : Observable) (mst : ℕ) : Prop :=
  IsProbabilityMeasure S.μm ∧ ProbabilityTheory.IsMarkovKernel (S.Qm o mst) ∧
  S.μm.bind (S.Qm o mst) ≪ S.μm ∧
  MemLp (fun x => ((S.μm.bind (S.Qm o mst)).rnDeriv S.μm x).toReal) 2 S.μm

/-- Definition 7.5 (`def:surgery-move`): exposed consequences of the exact named
construction. Group kernels are subprobabilities, their completions average to Q,
and acceptance functionals are their actual outgoing-mass integrals. The same mst
selects the bad set, group kernels, completion, acceptance and marked lift. -/
def SlabModel.ConstructedSurgery (S : SlabModel) (o : Observable) (m mst : ℕ) : Prop :=
  S.surgeryData o mst ∧
  (∀ a ∈ Finset.Icc 1 m, (∀ x, S.qGroup o mst a x Set.univ ≤ 1) ∧
    S.acceptance o mst S.μ a = (∫⁻ x, S.qGroup o mst a x Set.univ ∂S.μ).toReal) ∧
  S.totalAcceptance o mst S.μ = (1 / (m : ℝ)) * ∑ a ∈ Finset.Icc 1 m, S.acceptance o mst S.μ a ∧
  (∀ x A, S.Q o mst x A = ENNReal.ofReal (1 / (m : ℝ)) *
    ∑ a ∈ Finset.Icc 1 m, (S.qGroup o mst a x A +
      (1 - S.qGroup o mst a x Set.univ) * Measure.dirac x A)) ∧
  (S.preserves o mst → S.preservesCuts (S.Qm o mst))

/-- Chapter 11 (`sec:ncri-setting`): validity of a reference domain. -/
def Domain.Valid : Domain → Prop
  | .torus => True
  | .box Ω => Ω.Valid

/-- Sections 8.1 and 8.4 (`sec:thermal-setting`, `lem:thermal-useful`): deterministic
bridge setting. This has the alpha window and the torus local chart, with no thermal bound. -/
def UsefulSetting (sc : Spatial) (d : Domain) (q : ScaledParams) : Prop :=
  d.Valid ∧ ScaledValid d q ∧ q.α ∈ Set.Icc (sc.α0 / 2) (2 * sc.α0) ∧
  (match d with | .torus => 100 ≤ q.K | .box _ => True)

/-- Section 9.1 (`sec:slab-setting`): full physical slab setting, with beta greater
than delta replacing the temperature window. Configuration nonemptiness is explicit. -/
def LocalSlabSetting (W : World) (sc : Spatial) (d : Domain) (q : ScaledParams) : Prop :=
  SpatialAdmissible W sc ∧ UsefulSetting sc d q ∧ q.t ∈ Set.Ioc 0 1 ∧
  q.δ < q.β ∧ W.cfg d q.N q.K (q.r d)

/-- Equation (9.2) (`eq:slab-standing`): the additional local scale assumptions.
No global container thermal threshold is a premise of the local insertion lemma. -/
def SlabStanding (W : World) (sc : Spatial) (d : Domain) (q : ScaledParams) : Prop :=
  2 < q.D d ∧ (W.slab sc d q).scales ∧
  (match d with | .torus => 2000 ≤ q.K | .box _ => True)

/-- Section 9.1 and Equation (9.2) (`sec:slab-setting`, `eq:slab-standing`):
the complete standing setting, including positive time, the alpha window, and beta > delta. -/
def Standing (W : World) (sc : Spatial) (d : Domain) (q : ScaledParams) : Prop :=
  LocalSlabSetting W sc d q ∧ SlabStanding W sc d q

end SFLean.Skeleton
