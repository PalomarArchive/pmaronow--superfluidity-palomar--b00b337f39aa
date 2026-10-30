module

public import SFLean.Proofs.Surgery.Assembly
public import SFLean.Proofs.Surgery.A1
public import SFLean.Proofs.Surgery.A1Index
public import SFLean.Proofs.Surgery.A2Rate
public import SFLean.Proofs.Surgery.A2
public import SFLean.Proofs.Surgery.A3
public import SFLean.Proofs.Surgery.A4
public import SFLean.Proofs.Surgery.A5
public import SFLean.Proofs.Surgery.A6
public import SFLean.Proofs.Surgery.A7
public import SFLean.Proofs.Surgery.A8
public import SFLean.Proofs.Surgery.A9
public import SFLean.Proofs.Surgery.A10
public import SFLean.Proofs.Surgery.A11
public import SFLean.Proofs.Surgery.A12
public import SFLean.Proofs.Surgery.A13
public import SFLean.Proofs.Surgery.B1
public import SFLean.Proofs.Surgery.B1Factor
public import SFLean.Proofs.Surgery.B2Split
public import SFLean.Proofs.Surgery.B2
public import SFLean.Proofs.Surgery.B3
public import SFLean.Proofs.Surgery.B4
public import SFLean.Proofs.Surgery.B5
public import SFLean.Proofs.Surgery.B6
public import SFLean.Proofs.Surgery.B7
public import SFLean.Proofs.Surgery.B8
public import SFLean.Proofs.Surgery.B9
public import SFLean.Proofs.Surgery.B10
public import SFLean.Proofs.Surgery.B11
public import SFLean.Proofs.Surgery.B12
public import SFLean.Proofs.Surgery.B13
public import SFLean.Proofs.Surgery.B14
public import SFLean.Proofs.Surgery.V1

@[expose] public section

/-!
# Chapter 7: closed fixed-fiber Surgery results

Source: `06-surgery.tex`, Lemmas 7.3–7.13 and Theorem 7.14, Steps 1–6.
The assembly receives the proved node theorems, leaving only model data in these exports.
The same-group result is V2, with its explicit nonnegative C_ch condition.
The lattice and kernel bridges and corrected V1 witness are also exported.
-/
noncomputable section
namespace SFLean.Surgery

variable {I J Cell Grp P Skel : Type*}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [DecidableEq Grp] [MeasurableSpace P]

/-- All fixed-fiber Chapter 7 conclusions, with every node supplied by its proof. -/
theorem surgery_algebra_final (G : CellGeom Cell) (D : RowData I J Cell Grp)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData) :
    SurgeryAlgebraStatement G D F RM p :=
  assemble G D F RM p
    (node_a1 G D) (node_a1_index G D) (node_a2_rate G D) (node_a2 G D RM)
    (node_a3 G D) (node_a4 G D F RM) (node_a5 G D) (node_a6 G D RM)
    (node_a7 G D RM) node_a8 (node_a9 G D RM) (node_a10 G D RM)
    (node_a11 G D RM) node_a12 (node_b1 I P) (node_b1_factor F)
    (node_b2_split F) (node_b2 F) (node_b3 G D F p) (node_b4 G D F p)
    (node_b5 G D F RM p) (node_b6 F) (node_b7 G D F RM p)
    (node_b8 G D F p) (node_b9 G D F p) (node_b10 G D F RM p)
    (node_b11 G D F RM p) (node_b12 G D F RM p) (node_b13 G D F RM p)

variable (G : CellGeom Cell) (D : RowData I J Cell Grp) (F : Fiber I J P)
variable (RM : RouteMap G Skel) (p : ComparisonData)
section AssemblyExports
include G D F RM p

/-- Lemma 7.3: both insertion bounds. -/
theorem lem_surgery_insertion_final : LemSurgeryInsertionStatement G D F p :=
  lem_surgery_insertion G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.4: crossed pairings and the mass consequence. -/
theorem lem_surgery_sectors_final : LemSurgerySectorsStatement G D F p :=
  lem_surgery_sectors G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.6: normalization, reverse density and completed likelihood. -/
theorem lem_surgery_reverse_final : LemSurgeryReverseStatement G D F RM p :=
  lem_surgery_reverse G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.7: the three exact inner products. -/
theorem lem_surgery_easy_final : LemSurgeryEasyStatement G D F RM p :=
  lem_surgery_easy G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.8: equations (7.9) and (7.10). -/
theorem lem_surgery_four_final : LemSurgeryFourStatement G D F RM p :=
  lem_surgery_four G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.9: the separated-route identities. -/
theorem lem_surgery_exact_final : LemSurgeryExactStatement G D F RM p :=
  lem_surgery_exact G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.11: support, row budgets and changed fields. -/
theorem lem_surgery_fields_final : LemSurgeryFieldsStatement G D :=
  lem_surgery_fields G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.12: the summed labeling bound. -/
theorem lem_surgery_labels_final : LemSurgeryLabelsStatement G D RM :=
  lem_surgery_labels G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.13: all four fixed-fiber or generic instantiated parts. -/
theorem lem_surgery_cross_final : LemSurgeryCrossStatement G D F RM p :=
  lem_surgery_cross G D F RM p (surgery_algebra_final G D F RM p)

/-- Theorem 7.14, Steps 1–6: same-group bound V2 with 0 ≤ Cch. -/
theorem fiber_same_group_final : FiberSameGroupStatementV2 G D F RM p :=
  fiber_same_group G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.13(3) / Theorem 7.14: both cross-group fiber bounds. -/
theorem fiber_cross_group_final : FiberCrossGroupStatement G D F RM p :=
  fiber_cross_group G D F RM p (surgery_algebra_final G D F RM p)

/-- Theorem 7.14, Step 1: finite incoming densities and L² control. -/
theorem density_l2_final : DensityL2Statement G D F RM p :=
  density_l2 G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.6(2): the general unnormalized reverse test identity. -/
theorem reverse_density_final : ReverseDensityStatement F :=
  reverse_density G D F RM p (surgery_algebra_final G D F RM p)

/-- Lemma 7.8, equation (7.9), including positive finite divisors. -/
theorem four_integral_final : FourIntegralStatement G D F p :=
  (lem_surgery_four_final G D F RM p).1

/-- Lemma 7.8, equation (7.10), retaining the conjugated second rate. -/
theorem four_matchings_final : FourMatchingsStatement G D F RM p :=
  (lem_surgery_four_final G D F RM p).2

end AssemblyExports

/-- Definition 7.5: outgoing mass equals the routing acceptance indicator. -/
theorem outgoing_mass_final : OutgoingMassStatement G D RM :=
  node_a2 G D RM (node_a1_index G D (node_a1 G D)) (node_a2_rate G D)

/-- Lemma 7.13(4): interpolation from the explicit endpoint moment input. -/
theorem exponential_interpolation_final : ExponentialInterpolationStatement :=
  node_a12

/-- Lemma 7.8, Step 1: both concrete lattice geometry and ball bounds. -/
theorem lattice_ball_final : LatticeBallStatement :=
  node_a13

/-- Definition 7.5: the selected action and its completed Markov kernel. -/
theorem kernel_realization_final : KernelRealizationStatement G D F RM p :=
  (node_b14 G D F RM p (lem_surgery_reverse_final G D F RM p)
    (density_l2_final G D F RM p)).1

/-- Lemma 7.13: finite signed terms and their integrable Bochner product. -/
theorem signed_bochner_final : SignedBochnerStatement G D F RM p :=
  (node_b14 G D F RM p (lem_surgery_reverse_final G D F RM p)
    (density_l2_final G D F RM p)).2

/-- Corrected V1: a simultaneous nontrivial four-cell, sixteen-row witness. -/
theorem nonvacuity_v1_final : NodeV1Statement :=
  node_v1

end SFLean.Surgery
