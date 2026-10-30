module

public import SFLean.Full.Magnetic.OpenSetNodes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX078
open SFLean.Full.Defs SFLean.Full.Magnetic

def chartProject (N : ℕ) (M : Length) (X : Operators.Ambient N) :
    Paths.Configuration N M := Paths.projectConfiguration N M (ambientStart X)

def chartRepresentative (N : ℕ) (M : Length) (X : Paths.Configuration N M) :
    Operators.Ambient N := startAmbient (Paths.representative N M X)

def ambientCube (N : ℕ) (M : Length) : Set (Operators.Ambient N) :=
  {X | ∀ i c, X (i,c) ∈ Ico 0 M.val}

theorem startAmbient_ambientStart (N : ℕ) (X : Operators.Ambient N) :
    startAmbient (ambientStart X) = X := by
  ext d
  rfl

theorem ambientStart_startAmbient (N : ℕ) (X : Paths.Start N) :
    ambientStart (startAmbient X) = X := by
  ext i c
  rfl

theorem continuous_startAmbient (N : ℕ) :
    Continuous (startAmbient (N := N)) := by
  unfold startAmbient
  fun_prop

theorem continuous_ambientStart (N : ℕ) :
    Continuous (ambientStart (N := N)) := by
  unfold ambientStart Operators.position
  fun_prop

theorem continuous_chartProject (N : ℕ) (M : Length) :
    Continuous (chartProject N M) := by
  unfold chartProject Paths.projectConfiguration Paths.project ambientStart Operators.position
  fun_prop

theorem measurable_chartRepresentative (N : ℕ) (M : Length) :
    Measurable (chartRepresentative N M) := by
  have : Fact (0 < M.val) := ⟨M.property⟩
  have : BorelSpace (AddCircle M.val) := inferInstance
  have : SecondCountableTopology (AddCircle M.val) := inferInstance
  apply (continuous_startAmbient N).measurable.comp
  apply measurable_pi_lambda
  intro i
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply measurable_pi_lambda
  intro c
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco M.val 0).measurable.comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem chartProject_representative (N : ℕ) (M : Length) (X : Paths.Configuration N M) :
    chartProject N M (chartRepresentative N M X) = X := by
  have : Fact (0 < M.val) := ⟨M.property⟩
  have : BorelSpace (AddCircle M.val) := inferInstance
  have : SecondCountableTopology (AddCircle M.val) := inferInstance
  ext i c
  exact AddCircle.coe_equivIco (p := M.val) (a := 0)

theorem chartRepresentative_project (N : ℕ) (M : Length) {X : Operators.Ambient N}
    (hX : X ∈ ambientCube N M) :
    chartRepresentative N M (chartProject N M X) = X := by
  have : Fact (0 < M.val) := ⟨M.property⟩
  have : BorelSpace (AddCircle M.val) := inferInstance
  have : SecondCountableTopology (AddCircle M.val) := inferInstance
  ext d
  exact AddCircle.equivIco_coe_of_mem
    (by simpa only [zero_add, ambientStart, Operators.position, WithLp.toLp_ofLp] using hX d.1 d.2)

theorem representative_interior {N : ℕ} {M : Length} {X : Paths.Configuration N M}
    (hX : X ∈ cell N M) : Paths.representative N M X ∈ interiorCube N M := by
  rcases hX with ⟨Y, hY, rfl⟩
  have he := chartRepresentative_project N M (X := startAmbient Y)
    (fun i c => ⟨(hY i c).1.le, (hY i c).2⟩)
  have he' : Paths.representative N M (Paths.projectConfiguration N M Y) = Y := by
    simpa only [chartRepresentative, chartProject, ambientStart_startAmbient] using
      congrArg (ambientStart (N := N)) he
  rwa [he']

theorem domain_subset_cell (p : Problem) (hp : Valid p) : p.domain ⊆ cell p.N p.M :=
  subset_closure.trans hp.2.2.1

theorem chartRepresentative_mem (p : Problem) (hp : Valid p) {X : State p}
    (hX : X ∈ p.domain) : chartRepresentative p.N p.M X ∈ euclideanDomain p := by
  refine ⟨?_, ?_⟩
  · simpa only [chartRepresentative, ambientStart_startAmbient] using
      representative_interior (domain_subset_cell p hp hX)
  · change chartProject p.N p.M (chartRepresentative p.N p.M X) ∈ p.domain
    rwa [chartProject_representative]

theorem chartProject_mem (p : Problem) {X : Operators.Ambient p.N}
    (hX : X ∈ euclideanDomain p) : chartProject p.N p.M X ∈ p.domain := hX.2

theorem euclideanDomain_subset_cube (p : Problem) :
    euclideanDomain p ⊆ ambientCube p.N p.M := by
  intro X hX i c
  exact ⟨(hX.1 i c).1.le, (hX.1 i c).2⟩

theorem measurable_euclideanDomain (p : Problem) (hp : Valid p) :
    MeasurableSet (euclideanDomain p) := by
  have : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have : BorelSpace (AddCircle p.M.val) := inferInstance
  have : SecondCountableTopology (AddCircle p.M.val) := inferInstance
  have hc : IsOpen {X : Operators.Ambient p.N |
      ambientStart X ∈ interiorCube p.N p.M} := by
    change IsOpen {X : Operators.Ambient p.N | ∀ i c, X (i,c) ∈ Ioo 0 p.M.val}
    simp only [setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_iInter_of_finite
    intro c
    exact isOpen_Ioo.preimage (by fun_prop)
  exact hc.measurableSet.inter
    (hp.2.1.measurableSet.preimage (continuous_chartProject p.N p.M).measurable)

theorem cube_inter_preimage (p : Problem) (hp : Valid p) :
    ambientCube p.N p.M ∩ chartProject p.N p.M ⁻¹' p.domain = euclideanDomain p := by
  ext X
  constructor
  · rintro ⟨hX, hD⟩
    have hr := chartRepresentative_mem p hp hD
    rwa [chartRepresentative_project p.N p.M hX] at hr
  · intro hX
    exact ⟨euclideanDomain_subset_cube p hX, hX.2⟩

theorem chartProject_preserving_cube (hlaws : R02NamedLawsStatement)
    (N : ℕ) (M : Length) :
    MeasurePreserving (chartProject N M)
      ((Operators.ambientLaw N).restrict (ambientCube N M)) (Operators.torusLaw N M) := by
  have : Fact (0 < M.val) := ⟨M.property⟩
  have : BorelSpace (AddCircle M.val) := inferInstance
  have : SecondCountableTopology (AddCircle M.val) := inferInstance
  have hflat : ((Paths.startLaw N M).map (startAmbient (N := N))) =
      (Operators.ambientLaw N).restrict (ambientCube N M) := by
    rw [← hlaws.2 N, Measure.restrict_map (continuous_startAmbient N).measurable]
    · congr 1
    · simp only [ambientCube, setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun c =>
        measurableSet_Ico.preimage (by fun_prop)
  refine ⟨(continuous_chartProject N M).measurable, ?_⟩
  rw [← hflat, Measure.map_map (continuous_chartProject N M).measurable
    (continuous_startAmbient N).measurable]
  exact hlaws.1 N M

theorem chartProject_preserving (hlaws : R02NamedLawsStatement) (p : Problem) (hp : Valid p) :
    MeasurePreserving (chartProject p.N p.M)
      ((Operators.ambientLaw p.N).restrict (euclideanDomain p))
      ((Operators.torusLaw p.N p.M).restrict p.domain) := by
  have : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have : BorelSpace (AddCircle p.M.val) := inferInstance
  have : SecondCountableTopology (AddCircle p.M.val) := inferInstance
  have h := (chartProject_preserving_cube hlaws p.N p.M).restrict_preimage hp.2.1.measurableSet
  rwa [Measure.restrict_restrict
    (hp.2.1.measurableSet.preimage (continuous_chartProject p.N p.M).measurable),
    inter_comm, cube_inter_preimage p hp] at h

theorem chartRepresentative_preserving (hlaws : R02NamedLawsStatement)
    (p : Problem) (hp : Valid p) :
    MeasurePreserving (chartRepresentative p.N p.M)
      ((Operators.torusLaw p.N p.M).restrict p.domain)
      ((Operators.ambientLaw p.N).restrict (euclideanDomain p)) := by
  have : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have : BorelSpace (AddCircle p.M.val) := inferInstance
  have : SecondCountableTopology (AddCircle p.M.val) := inferInstance
  refine ⟨measurable_chartRepresentative p.N p.M, ?_⟩
  rw [← (chartProject_preserving hlaws p hp).map_eq,
    Measure.map_map (measurable_chartRepresentative p.N p.M)
      (continuous_chartProject p.N p.M).measurable]
  calc
    _ = ((Operators.ambientLaw p.N).restrict (euclideanDomain p)).map id := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_mem (measurable_euclideanDomain p hp)] with X hX
      exact chartRepresentative_project p.N p.M (euclideanDomain_subset_cube p hX)
    _ = _ := Measure.map_id

end SFLean.Full.W.MGX078
