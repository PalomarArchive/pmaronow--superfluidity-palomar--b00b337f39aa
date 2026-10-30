module

public import SFLean.W.MGX031.Angular
public import SFLean.W.OPW006.ContainerTestLinearity
public import SFLean.W.OPW008.ScalarInjective
public import SFLean.W.OPW012.InfiniteDimension
public import SFLean.W.OPW017.AngularBound
public import SFLean.W.OPW018.Container
public import SFLean.W.OPW020.CubeCompactEmbedding
public import SFLean.W.OPW021.CompactEmbeddingRestriction
public import SFLean.W.OPW022.ClosedRotation
public import SFLean.W.OPW061.CompactBasis
public import SFLean.W.OPW062.PositiveShiftedResolvent
public import SFLean.W.OPW063.ResolventEigenfamily
public import SFLean.W.OPW064.Minmax
public import SFLean.Full.Operators.Easy

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology Pointwise

namespace SFLean.Full.W.MGX031

open SFLean.Full.Operators
open SFLean.Full.Magnetic hiding R3
open SFLean.Full.Defs

theorem container_open {g : Gas} (hg : ValidGas g) : IsOpen (container g) := by
  exact hg.2.2.1.smul₀ (ne_of_gt g.L.property)

theorem container_bounded {g : Gas} (hg : ValidGas g) : Bornology.IsBounded (container g) := by
  exact (lipschitzWith_smul g.L.val).isBounded_image hg.2.2.2.1

theorem container_nonempty {g : Gas} (hg : ValidGas g) :
    (containerAllowed g.N (container g) g.exclusion).Nonempty := by
  obtain ⟨X, hX, hdist⟩ := hg.2.2.2.2.2
  refine ⟨startAmbient X, ?_, ?_⟩
  · intro j
    exact hX j
  · intro i j hij
    simpa only [dist_eq_norm, position, startAmbient, PiLp.toLp_apply] using hdist i j hij

theorem closed_container_forms : ContainerClosedFormsStatement :=
  containerClosedForms
    SFLean.Full.W.OPW006.ContainerTestLinearityStatement_holds
    SFLean.Full.W.OPW008.ContainerScalarInjectiveStatement_holds
    SFLean.Full.W.OPW017.ContainerAngularBoundStatement_holds
    SFLean.Full.W.OPW022.ContainerClosedRotationTransferStatement_holds
    SFLean.Full.W.OPW018.ContainerRotatingPairStatement_holds

theorem compact_container_forms (N : ℕ) (U : Set R3) (a : ℝ)
    (hU : Bornology.IsBounded U) : HasCompactFormEmbedding (containerFormDomain N U a) :=
  containerCompactEmbedding SFLean.Full.W.OPW006.ContainerTestLinearityStatement_holds
    containingCube containerDomainMonotonicity
    SFLean.Full.W.OPW020.CubeCompactEmbeddingStatement_holds
    (fun _ => SFLean.Full.W.OPW021.CompactEmbeddingRestrictionStatement_holds) N U a hU

theorem minmax_spectrum {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (hq : IsClosedForm D q)
    (hb : FormPairLaws D b q) (hK : HasCompactFormEmbedding D)
    (hinf : InfiniteFormDimensionStatement D) : ∃ u, IsMinmaxEigenfamily D q b u := by
  let : CompleteSpace (physicalSpace D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.W.OPW062.PositiveShiftedResolventStatement_holds D q b hq hb hK
  obtain ⟨r, e, he⟩ := SFLean.Full.W.OPW061.compactBasisEnumeration_on_complete_carrier
    compactResolution D R hinf hRc hRs hRi hRp
  obtain ⟨u, hu⟩ := SFLean.Full.W.OPW063.ResolventToFormEigenfamilyStatement_holds
    D q b c R r e hq hb hR he
  have hm := SFLean.Full.W.OPW064.MinmaxCharacterizationStatement_holds D q b _ u hq hb hu
  refine ⟨u, ?_, ?_⟩
  · intro k
    rw [hm k]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  · convert hu using 1
    funext k
    rw [hm k, EReal.toReal_coe]

theorem rotating_spectrum {g : Gas} (hg : ValidGas g) (center field : R3) :
    IsClosedForm (gasDomain g) (rotatingVectorEnergy center field) ∧
    FormPairLaws (gasDomain g) (rotatingVectorPair center field)
      (rotatingVectorEnergy center field) ∧
    ∃ u, IsMinmaxEigenfamily (gasDomain g) (rotatingVectorEnergy center field)
      (rotatingVectorPair center field) u := by
  obtain ⟨n, r, hn, rfl⟩ := exists_unit_field field
  rw [rotatingVectorEnergy_smul, rotatingVectorPair_smul]
  obtain ⟨hq, hb⟩ := (closed_container_forms g.N (container g) g.exclusion
    (container_open hg) (container_bounded hg)).2 n center hn r
  refine ⟨hq, hb, minmax_spectrum _ _ _ hq hb ?_ ?_⟩
  · exact compact_container_forms _ _ _ (container_bounded hg)
  · exact SFLean.Full.W.OPW012.ContainerInfiniteDimensionStatement_holds g.N
      (by have := hg.1; omega) (container g) g.exclusion (container_open hg) hg.2.1
      (container_nonempty hg)

end SFLean.Full.W.MGX031
