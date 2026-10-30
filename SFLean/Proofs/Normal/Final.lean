module

public import SFLean.Proofs.Normal.Assembly
public import SFLean.Proofs.Normal.Scalar
public import SFLean.Proofs.Normal.WindingBounds
public import SFLean.Proofs.Normal.Isotropy
public import SFLean.Proofs.Normal.TailsAndPz
public import SFLean.Proofs.Normal.Response
public import SFLean.Proofs.Normal.Ratios
public import SFLean.Proofs.Normal.Lattice
public import SFLean.Proofs.Normal.Numerics
public import SFLean.Proofs.Normal.Zeta
public import SFLean.Proofs.Normal.HeatAmgm
public import SFLean.Proofs.Normal.FinitePhase
public import SFLean.Proofs.Normal.Density
public import SFLean.Proofs.Normal.Activity
public import SFLean.Proofs.Normal.NormalBounds
public import SFLean.Proofs.Normal.Decay
public import SFLean.Proofs.Normal.UniformPhase
public import SFLean.Proofs.Normal.UniformIntegrability
public import SFLean.Proofs.Normal.DistributionMoments
public import SFLean.Proofs.Normal.ScalingUpper
public import SFLean.Proofs.Normal.ScalingLimit
public import SFLean.Proofs.Normal.NormalModel
public import SFLean.Proofs.Normal.ScalingModel

@[expose] public section

/-!
Final Normal results, manuscript edaf382, from the proved nodes and assembly.
Corollary 1.4 uses its thermodynamic V2 contract with both size limits.
Theorem 1.1 remains a separate imported statement for its lower covariance bound.
-/

namespace SFLean.Normal

/-- Lemma 3.9, Theorem 3.10, and Proposition 3.14 consequences together. -/
theorem winding_integrability_and_bounds_final (G : TorusGas) (hI : NormalImports G) :
    ThmIdIntegrabilityStatement G ∧ ThmIdVarBoundStatement G ∧
      LemIdMomentsTorusStatement G ∧ PropIdWindingBoundsStatement G :=
  winding_integrability_and_bounds G hI.basic hI.mgf hI.pc node_n1a (node_n1 G)

/-- Lemma 3.9, torus radial exponential integrability. -/
theorem lem_id_moments_torus_final (G : TorusGas) (hI : NormalImports G) :
    LemIdMomentsTorusStatement G :=
  (winding_integrability_and_bounds_final G hI).2.2.1

/-- Theorem 3.10, directional measurability, second moments, and exponentials. -/
theorem thm_id_integrability_final (G : TorusGas) (hI : NormalImports G) :
    ThmIdIntegrabilityStatement G :=
  (winding_integrability_and_bounds_final G hI).1

/-- Theorem 3.10, equation (3.24), the directional variance bound. -/
theorem thm_id_var_bound_final (G : TorusGas) (hI : NormalImports G) :
    ThmIdVarBoundStatement G :=
  (winding_integrability_and_bounds_final G hI).2.1

/-- Proposition 3.14, the response bounds used in Normal. -/
theorem prop_id_winding_bounds_final (G : TorusGas) (hI : NormalImports G) :
    PropIdWindingBoundsStatement G :=
  (winding_integrability_and_bounds_final G hI).2.2.2

/-- Theorem 3.10, zero means, isotropic covariance, and directional second moments. -/
theorem thm_id_subgaussian_isotropy_final (G : TorusGas) (hI : NormalImports G) :
    ThmIdIsotropyStatement G :=
  thm_id_subgaussian_isotropy G hI.basic hI.mgf hI.sym hI.pc
    node_n1a (node_n1 G) (node_n2 G)

/-- Corollary 3.11, both tail conclusions and the moment estimates. -/
theorem cor_id_tails_final (G : TorusGas) (hI : NormalImports G) :
    CorIdTailsStatement G :=
  cor_id_tails G hI.basic hI.mgf hI.sym hI.pc
    node_n1a (node_n1 G) (node_n2 G) (node_n3 G)

/-- Corollary 3.11, upper tails, Gamma moments, and the fourth moment. -/
theorem cor_id_tail_moments_final (G : TorusGas) (hI : NormalImports G) :
    CorIdTailMomentsStatement G :=
  (cor_id_tails_final G hI).1

/-- Corollary 3.11, equation (3.27), the positive lower tail. -/
theorem cor_id_pz_final (G : TorusGas) (hI : NormalImports G) :
    CorIdPzStatement G :=
  (cor_id_tails_final G hI).2

/-- Lemma 4.1, the telescoping partition-function consequence. -/
theorem lem_normal_ratio_consequence_final (G : TorusGas) (hI : NormalImports G) :
    LemNormalRatioConsequenceStatement G :=
  (lem_normal_ratio_consequence G hI (node_n5 G)).1

/-- Theorem 1.5 proof, the domain nonemptiness induction. -/
theorem normal_domain_final (G : TorusGas) (hI : NormalImports G) :
    NormalDomainStatement G :=
  (lem_normal_ratio_consequence G hI (node_n5 G)).2

/-- Lemma 4.4, the variance and response estimates. -/
theorem lem_normal_response_final (G : TorusGas) (hI : NormalImports G) :
    LemNormalResponseStatement G :=
  lem_normal_response G hI node_n1a (node_n1 G) (node_n2 G) (node_n3 G) (node_n4 G)

/-- Theorem 4.5, parts (a) and (b), with a lower-integral cycle-count bound. -/
theorem thm_normal_finite_final (G : TorusGas) (hI : NormalImports G) :
    ThmNormalFiniteStatement G :=
  thm_normal_finite G hI node_n1a (node_n1 G) (node_n2 G) (node_n3 G)
    (node_n4 G) (node_n5 G) node_n6 node_n7a node_n7b node_n7c (node_n8 G)

/-- Theorem 4.5(a), probability and lower-integral cycle-count bounds. -/
theorem thm_normal_finite_part_a_final (G : TorusGas) (hI : NormalImports G) :
    ThmNormalFinitePartAStatement G :=
  (thm_normal_finite_final G hI).1

/-- Theorem 4.5(b), response and variance estimates. -/
theorem thm_normal_finite_part_b_final (G : TorusGas) (hI : NormalImports G) :
    ThmNormalFinitePartBStatement G :=
  (thm_normal_finite_final G hI).2

/-- Theorem 1.5, finite-box estimates and both uniform limits. -/
theorem thm_main_normal_final (G : TorusGas) (hI : NormalImports G) :
    ThmMainNormalStatement G :=
  thm_main_normal G hI node_n1a (node_n1 G) (node_n2 G) (node_n3 G)
    (node_n4 G) (node_n5 G) node_n6 node_n7a node_n7b node_n7c (node_n8 G)
    node_n9a node_n9b (node_n10 G) node_n11a (node_n11b G)

/-- Corollary 1.4 proof, the explicit uniform norm-moment constant. -/
theorem winding_scaling_moment_bound_final (G : TorusGas) (hI : NormalImports G) :
    WindingScalingMomentBoundStatement G :=
  (node_n13_upper G hI.basic hI.mgf (cor_id_tail_moments_final G hI)).1

/-- Corollary 1.4 V2, with explicit thermodynamic size limits. -/
theorem cor_main_winding_scaling_v2_final (G : TorusGas) (hI : NormalImports G)
    (c0 c1 κT α0 : ℝ) (h11 : Thm11Statement G c0 c1 κT α0) :
    CorMainWindingScalingStatementV2 G c0 c1 κT α0 :=
  cor_main_winding_scaling_v2 G hI.basic hI.mgf hI.sym hI.pc
    node_n1a (node_n1 G) (node_n2 G) (node_n3 G)
    node_n12 node_n12b (node_n13_upper G) (node_n13 G) c0 c1 κT α0 h11

/-- N14a, simultaneous normal imports and an explicit dilute thermodynamic sequence. -/
theorem node_n14a_final : NodeN14aStatement :=
  node_n14a

/-- N14b, a positive temperature window and a limit with nonzero covariance. -/
theorem node_n14b_final : NodeN14bStatement :=
  node_n14b

end SFLean.Normal
