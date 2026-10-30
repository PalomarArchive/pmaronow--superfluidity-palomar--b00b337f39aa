module

public import SFLean.Proofs.Variance.AssemblyV2
public import SFLean.Proofs.Variance.Likelihood
public import SFLean.Proofs.Variance.Hcr
public import SFLean.Proofs.Variance.MixtureApply
public import SFLean.Proofs.Variance.MixtureUnsigned
public import SFLean.Proofs.Variance.MixtureSigned
public import SFLean.Proofs.Variance.FiberGluing
public import SFLean.Proofs.Variance.SlabBridge
public import SFLean.Proofs.Variance.CompletionGlue
public import SFLean.Proofs.Variance.MarkedDisintegrationV2
public import SFLean.Proofs.Variance.OneSlabComparisonV2
public import SFLean.Proofs.Variance.OneSlabV2
public import SFLean.Proofs.Variance.SharpBool

@[expose] public section

/-!
# Final closure of the variance target

Source: Aronow–Lopatto, commit `edaf382`, Chapter 5, Definition 5.1,
Lemmas 5.2–5.5 and Proposition 5.6; Chapter 7, Theorem 7.14 Step 7.
Every node premise is supplied by its proved theorem. Proposition 5.6 uses
the corrected V2 branch with measurable cut singletons. Its standard-Borel
wrapper is the frozen statement. The generalized original N16 is not used.
-/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace SFLean.Variance

/-- Definition 5.1 (`def:var-completion`): completion is a probability kernel. -/
theorem def_var_completion_final : DefVarCompletionStatement :=
  def_var_completion node_kernel_basics

/-- Definition 5.1 (`def:var-completion`): completion, finiteness and the completed image law. -/
theorem kernel_basics_final : KernelBasicsStatement := node_kernel_basics

/-- Section 5.1 (`sec:var-hcr`): compute divergence from a measurable density. -/
theorem density_formula_final : DensityFormulaStatement := node_density_formula

/-- Section 5.1 (`sec:var-hcr`): normalization, finite divergence, L² and second moments. -/
theorem chi_square_api_final : ChiSquareApiStatement :=
  node_chi_square_api density_formula_final

/-- Lemma 5.2(1) (`eq:var-likelihood`): the generalized likelihood formula. -/
theorem lem_var_hcr_part1_core_final : LemVarHcrPart1CoreStatement :=
  node_likelihood node_kernel_basics node_density_formula

/-- Lemma 5.2(2) (`eq:var-gain`): the general centered gain identity. -/
theorem general_gain_final : GeneralGainStatement :=
  (node_gain node_kernel_basics chi_square_api_final node_integral_comp
    node_cauchy_schwarz).1

/-- Lemma 5.2(2) (`eq:var-gain`): accepted increments compute the completed gain. -/
theorem completion_gain_final : CompletionGainStatement :=
  (node_gain node_kernel_basics chi_square_api_final node_integral_comp
    node_cauchy_schwarz).2

/-- Lemma 5.2(2) (`eq:var-hcr`): general HCR, including its zero-divergence case. -/
theorem general_hcr_final : GeneralHcrStatement :=
  node_hcr chi_square_api_final node_cauchy_schwarz general_gain_final

/-- Lemma 5.2 (`lem:var-hcr`): both printed parts on standard Borel spaces. -/
theorem lem_var_hcr_final : LemVarHcrStatement :=
  lem_var_hcr node_kernel_basics node_density_formula node_chi_square_api
    node_integral_comp node_cauchy_schwarz node_likelihood node_gain node_hcr

/-- Lemma 5.3 (`eq:var-mixture`): the unsigned generalized core. -/
theorem lem_var_mixture_unsigned_final : LemVarMixtureUnsignedCoreStatement :=
  node_mixture_unsigned node_mixture_apply chi_square_api_final

/-- Lemma 5.3 (`eq:var-mixture-signed`): the signed generalized core. -/
theorem lem_var_mixture_signed_final : LemVarMixtureSignedCoreStatement :=
  node_mixture_signed lem_var_mixture_unsigned_final node_cauchy_schwarz chi_square_api_final

/-- Lemma 5.3 (`lem:var-mixture`): unsigned and signed standard-Borel formulas. -/
theorem lem_var_mixture_final : LemVarMixtureStatement :=
  lem_var_mixture node_density_formula node_chi_square_api node_mixture_apply
    node_cauchy_schwarz node_mixture_unsigned node_mixture_signed

/-- Lemma 5.4 (`eq:var-fibers`): normalized fibre densities and divergence, generalized core. -/
theorem lem_var_fibers_core_final : LemVarFibersCoreStatement :=
  (node_fibers node_density_formula (node_fiber_conull node_fiber_rectangle)).1

/-- Lemma 5.4 (`lem:var-fibers`): the frozen standard-Borel wrapper. -/
theorem lem_var_fibers_final : LemVarFibersStatement :=
  lem_var_fibers node_density_formula node_fiber_rectangle node_fiber_conull node_fibers

/-- Lemma 5.4′ (`thm:surgery`, Step 7): jointly measurable fibre densities glue globally. -/
theorem lem_var_fibers_gluing_final : LemVarFibersGluingStatement :=
  lem_var_fibers_gluing node_density_formula node_fiber_gluing

/-- Lemma 5.5 (`eq:var-slabs`): the kernel-form core and uniform lower bound. -/
theorem lem_var_slabs_core_final : LemVarSlabsCoreStatement := by
  have hMoments : ConditionalMomentsStatement := node_conditional_moments node_integral_comp
  have hTotal : TotalVarianceStatement :=
    node_total_variance hMoments (node_conditional_orthogonality hMoments)
  have hPieceGain : PieceGainIdentityStatement :=
    node_piece_gain chi_square_api_final node_integral_comp
    node_cauchy_schwarz general_gain_final
  have hSlabs : PieceHcrStatement ∧ LemVarSlabsCoreStatement :=
    node_slabs node_cauchy_schwarz hMoments hTotal hPieceGain
  exact @And.right PieceHcrStatement LemVarSlabsCoreStatement hSlabs

/-- Lemma 5.5 (`lem:var-slabs`): mutual conditional independence and the condVar identity. -/
theorem lem_var_slabs_final : LemVarSlabsStatement :=
  lem_var_slabs lem_var_slabs_core_final node_slab_bridge

/-- Completion glue (`def:var-completion`): averaging commutes with completion. -/
theorem completion_mixture_final : CompletionMixtureStatement :=
  (node_completion_glue node_kernel_basics).1

/-- Completion glue (`thm:surgery`): dominated accepted kernels inherit continuity and convergence. -/
theorem accepted_kernel_transfer_final : AcceptedKernelTransferStatement :=
  (node_completion_glue node_kernel_basics).2

/-- Proposition 5.6 (`eq:var-one-slab`): corrected generalized core. -/
theorem prop_var_one_slab_core_v2_final : PropVarOneSlabCoreStatementV2 :=
  (variance_assembly_v2 node_marked_disintegration_v2 node_one_slab_comparison_v2
    node_one_slab_v2).1

/-- Proposition 5.6 (`prop:var-one-slab`): corrected printed-time wrapper. -/
theorem prop_var_one_slab_v2_final : PropVarOneSlabStatementV2 :=
  (variance_assembly_v2 node_marked_disintegration_v2 node_one_slab_comparison_v2
    node_one_slab_v2).2.1

/-- Proposition 5.6 (`prop:var-one-slab`): frozen standard-Borel statement, recovered via V2. -/
theorem prop_var_one_slab_final : PropVarOneSlabStatement :=
  (variance_assembly_v2 node_marked_disintegration_v2 node_one_slab_comparison_v2
    node_one_slab_v2).2.2

/-- Proposition 5.6 (`prop:var-one-slab`): concrete Chapter 3 import entry point, corrected core. -/
theorem prop_var_one_slab_of_import_v2_final
    {Ω CSpace RSpace Cut D M Path : Type} [MeasurableSpace Ω]
    [MeasurableSpace CSpace] [MeasurableSpace RSpace] [MeasurableSpace Cut]
    [MeasurableSingletonClass Cut] [MeasurableSpace D] [MeasurableSpace M] [MeasurableSpace Path]
    [MeasurableSpace.CountablyGenerated Cut] [MeasurableSpace.CountablyGenerated D]
    [MeasurableSpace.CountablyGenerated M] (n : ℕ) (hn : 1 ≤ n)
    (A : OneSlabData Ω CSpace RSpace Cut D M Path n) (hI : PropIdSlabsStatement A)
    (Q : Kernel (((Cut × Cut) × D) × M) (((Cut × Cut) × D) × M)) (g h : ℝ)
    (hQ : OneSlabMove A Q g h) :
    MemLp A.O 2 A.μ ∧ Integrable (fun z => A.φ z.1) (markedLaw A) ∧
      Integrable (fun z => A.φ z.1) (Q ∘ₘ markedLaw A) ∧
      0 < h ∧ (n : ℝ) * g ^ 2 / h ≤ variance A.O A.μ :=
  prop_var_one_slab_of_import_v2 prop_var_one_slab_core_v2_final n hn A hI Q g h hQ

/-- N20 (`lem:var-hcr`, `prop:var-one-slab`): positive-gain sharp Bool instance. -/
theorem sharp_bool_final : SharpBoolModelStatement := node_sharp_bool

end SFLean.Variance
