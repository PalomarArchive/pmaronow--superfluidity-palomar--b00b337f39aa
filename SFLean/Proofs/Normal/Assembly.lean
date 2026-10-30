module

public import SFLean.Statements.Normal.Nodes

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Complete conditional assembly for L4, manuscript edaf382.
Every analytical node and imported result is passed explicitly. The unresolved literal sequence
reading of Corollary 1.4 is confined to node N13c and is absent from its V2 assembly.
-/
noncomputable section
namespace SFLean.Normal

/-- Theorem 3.10, Lemma 3.9, and Proposition 3.14 consequences assembled from N1. -/
theorem winding_integrability_and_bounds (G : TorusGas)
    (hB : BasicStatement G) (hM : Thm310MGFStatement G) (hPC : PCStatement G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G) :
    ThmIdIntegrabilityStatement G ∧ ThmIdVarBoundStatement G ∧
      LemIdMomentsTorusStatement G ∧ PropIdWindingBoundsStatement G :=
  h1 hScalar hB hM hPC

/-- Theorem 3.10, mean and covariance consequences assembled from N1 and N2. -/
theorem thm_id_subgaussian_isotropy (G : TorusGas)
    (hB : BasicStatement G) (hM : Thm310MGFStatement G)
    (hS : Thm310SymStatement G) (hPC : PCStatement G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G) (h2 : NodeN2Statement G) :
    ThmIdIsotropyStatement G :=
  h2 hB hS (h1 hScalar hB hM hPC).1

/-- Corollary 3.11, including its Paley--Zygmund conclusion. -/
theorem cor_id_tails (G : TorusGas)
    (hB : BasicStatement G) (hM : Thm310MGFStatement G)
    (hS : Thm310SymStatement G) (hPC : PCStatement G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G)
    (h2 : NodeN2Statement G) (h3 : NodeN3Statement G) : CorIdTailsStatement G := by
  have hInt := (h1 hScalar hB hM hPC).1
  exact h3 hScalar hB hM hInt (h2 hB hS hInt)

/-- Lemma 4.1, telescoping consequence and the domain induction needed by Theorem 1.5. -/
theorem lem_normal_ratio_consequence (G : TorusGas) (hI : NormalImports G)
    (h5 : NodeN5Statement G) : LemNormalRatioConsequenceStatement G ∧ NormalDomainStatement G :=
  h5 hI.basic hI.domainMono hI.insertion

/-- Lemma 4.4, assembled from integrability, isotropy, and the fourth-moment estimate. -/
theorem lem_normal_response (G : TorusGas) (hI : NormalImports G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G)
    (h2 : NodeN2Statement G) (h3 : NodeN3Statement G) (h4 : NodeN4Statement G) :
    LemNormalResponseStatement G := by
  have hInt := (h1 hScalar hI.basic hI.mgf hI.pc).1
  have hIso := h2 hI.basic hI.sym hInt
  exact h4 hI.basic hI.pc hInt hIso (h3 hScalar hI.basic hI.mgf hInt hIso).1

/-- Theorem 4.5, both printed parts, from the full finite-box node chain. -/
theorem thm_normal_finite (G : TorusGas) (hI : NormalImports G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G)
    (h2 : NodeN2Statement G) (h3 : NodeN3Statement G)
    (h4 : NodeN4Statement G) (h5 : NodeN5Statement G)
    (h6 : NodeN6Statement) (h7a : NodeN7aStatement)
    (h7b : NodeN7bStatement) (h7c : NodeN7cStatement) (h8 : NodeN8Statement G) :
    ThmNormalFiniteStatement G := by
  have hFs := (h1 hScalar hI.basic hI.mgf hI.pc).2.2.2
  exact h8 h6 h7a h7b h7c hI (h5 hI.basic hI.domainMono hI.insertion).1
    (lem_normal_response G hI hScalar h1 h2 h3 h4) hFs

/-- Theorem 1.5, complete conditional assembly, including both uniform limits. -/
theorem thm_main_normal (G : TorusGas) (hI : NormalImports G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G)
    (h2 : NodeN2Statement G) (h3 : NodeN3Statement G)
    (h4 : NodeN4Statement G) (h5 : NodeN5Statement G)
    (h6 : NodeN6Statement) (h7a : NodeN7aStatement)
    (h7b : NodeN7bStatement) (h7c : NodeN7cStatement) (h8 : NodeN8Statement G)
    (h9a : NodeN9aStatement) (h9 : NodeN9Statement) (h10 : NodeN10Statement G)
    (h11a : NodeN11aStatement) (h11 : NodeN11Statement G) : ThmMainNormalStatement G := by
  have hFinite := thm_normal_finite G hI hScalar h1 h2 h3 h4 h5 h6 h7a h7b h7c h8
  have hDom := (h5 hI.basic hI.domainMono hI.insertion).2
  intro ε a ρ N L hr
  have hb := h10 hI hDom hFinite h7a h9a h9 ε a ρ N L hr
  exact ⟨hb, h11 hI h11a ε a ρ N L hr hb⟩

/-- Corollary 1.4 V2, complete thermodynamic assembly. Theorem 1.1 enters only N13b. -/
theorem cor_main_winding_scaling_v2 (G : TorusGas)
    (hB : BasicStatement G) (hM : Thm310MGFStatement G)
    (hS : Thm310SymStatement G) (hPC : PCStatement G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G)
    (h2 : NodeN2Statement G) (h3 : NodeN3Statement G)
    (h12 : NodeN12Statement) (h12b : NodeN12bStatement)
    (h13a : NodeN13UpperStatement G) (h13 : NodeN13Statement G)
    (c0 c1 κT α0 : ℝ) (h11 : Thm11Statement G c0 c1 κT α0) :
    CorMainWindingScalingStatementV2 G c0 c1 κT α0 := by
  obtain ⟨hInt, hVar, _, _⟩ := h1 hScalar hB hM hPC
  have hIso := h2 hB hS hInt
  have hTail := (h3 hScalar hB hM hInt hIso).1
  intro a ρ T hr N L hs hN hL hρ
  have hu := (h13a hB hM hTail).2 a ρ T hr.1 hr.2.1 hr.2.2.2.2.2.2.1 N L hs hρ
  exact ⟨hu, h13 h12 h12b hB hPC hVar hIso c0 c1 κT α0 h11 a ρ T hr N L hs hN hL hρ hu⟩

/-- Corollary 1.4 literal contract, conditional also on the isolated unresolved N13c obligation. -/
theorem cor_main_winding_scaling (G : TorusGas)
    (hB : BasicStatement G) (hM : Thm310MGFStatement G)
    (hS : Thm310SymStatement G) (hPC : PCStatement G)
    (hScalar : NodeN1aStatement) (h1 : NodeN1Statement G)
    (h2 : NodeN2Statement G) (h3 : NodeN3Statement G)
    (h12 : NodeN12Statement) (h12b : NodeN12bStatement)
    (h13a : NodeN13UpperStatement G) (h13 : NodeN13Statement G)
    (hPrinted : NodeN13PrintedStatement G)
    (c0 c1 κT α0 : ℝ) (h11 : Thm11Statement G c0 c1 κT α0) :
    CorMainWindingScalingStatement G c0 c1 κT α0 :=
  hPrinted c0 c1 κT α0 h11
    (cor_main_winding_scaling_v2 G hB hM hS hPC hScalar h1 h2 h3 h12 h12b h13a h13
      c0 c1 κT α0 h11)

/-- Corollary 1.4, a literal proof would imply the version with explicit size limits. -/
theorem cor_main_winding_scaling_to_v2 (G : TorusGas) (c0 c1 κT α0 : ℝ)
    (h : CorMainWindingScalingStatement G c0 c1 κT α0) :
    CorMainWindingScalingStatementV2 G c0 c1 κT α0 := by
  intro a ρ T hr N L hs _ _ hρ
  exact h a ρ T hr N L hs hρ

end SFLean.Normal
