module

public import SFLean.Full.Torus.Targets
public import SFLean.Proofs.Variance.Final

@[expose] public section

/-! Proposition 10.1: actual surgery, actual marked gain, L2, and operator response. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

def cycleMove (p : SlabParams) (z z' : Marked p) (I : List (Row p)) : Prop :=
  selected p z ∧ selected p z' ∧ expose p z = expose p z' ∧ I.Nodup ∧ 3 ≤ I.length ∧
  (∀ i ∈ I, i ∈ retained p z.2) ∧
  SFLean.Full.Routes.isRoute ((I.map (fun i => anchor p (expose p z) i)).map (routeCell p)) ∧
  (∀ i ∈ I, z'.1.2.1.val i = z.1.2.1.val (I.formPerm i)) ∧
  (∀ i ∉ I, pathOf p z'.1 i = pathOf p z.1 i ∧ z'.1.2.1.val i = z.1.2.1.val i)
def routeHomology (p : SlabParams) (z : Marked p) (I : List (Row p)) : R3 :=
  WithLp.toLp 2 (fun c => (SFLean.Full.Routes.homology
    ((I.map (fun i => anchor p (expose p z) i)).map (routeCell p)) c : ℝ))
def CyclicWindingStatement : Prop :=
  ∀ p, standing p → ∀ z z' I, cycleMove p z z' I →
    slabWinding p z'-slabWinding p z = routeHomology p z I
def WindingGainBridgeStatement : Prop :=
  CyclicWindingStatement → SlabProbabilityStatement → ∀ c, Prepared c → ∀ p, ScaledInput c p →
    ∀ A : SurgeryAdapter p, EncodingAgreement c p A → MoveEstimates c p (liftedQ A) →
    (model A).ConstructionLaws →
    SFLean.SkeletonB.SurgeryPart2Holds (model A) (surgeryRC c.toRouteChoice) (groupBase c.toGroupChoice) →
      Integrable (phi p) (markedSlab p) ∧ Integrable (phi p) ((markedSlab p).bind (liftedQ A)) ∧
        1/2 ≤ SFLean.Variance.meanGain (markedSlab p) (liftedQ A) (phi p)
def VulnerableParameterBridgeStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p →
    UsefulAt p c.H ∧ (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 ∧
      16 ≤ qu p c.H*p.M ∧ c.p1 ∈ Ioo (0 : ℝ) 1
def VulnerableTheoremStatement : Prop :=
  ∀ p, standing p → ∀ H > 0, ∀ b ∈ Ioo (0 : ℝ) 1, UsefulAt p H →
    (p.m : ℝ)*p.M ≤ p.sc.ℓ*D p/2 → 16 ≤ qu p H*p.M → jointBound p H b → VulnerableAt p H b
def MoveSupplyStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p →
    ∃ Q : ProbabilityTheory.Kernel (Marked p) (Marked p), MoveEstimates c p Q ∧
      Integrable (phi p) (markedSlab p) ∧ Integrable (phi p) ((markedSlab p).bind Q) ∧
        1/2 ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p)
def OneSlabAmplificationAdapterStatement : Prop :=
  SFLean.Variance.PropVarOneSlabStatement →
  ∀ p, standing p → ∀ Q : ProbabilityTheory.Kernel (Marked p) (Marked p),
    ProbabilityTheory.IsMarkovKernel Q → SFLean.Variance.Preserves (markedSlab p) (cuts p) Q →
    (markedSlab p).bind Q ≪ markedSlab p →
    ∀ g h : ℝ, 0 < g → 0 < h →
      Integrable (phi p) (markedSlab p) → Integrable (phi p) ((markedSlab p).bind Q) →
      g ≤ SFLean.Variance.meanGain (markedSlab p) Q (phi p) →
      SFLean.Variance.chiSq ((markedSlab p).bind Q) (markedSlab p) ≤ ENNReal.ofReal h →
      MemLp (fun s => winding p.N (side p) s 0) 2 (bose p.N (side p) (r p) p.β) ∧
        (⌊p.β.val/(2*p.t.val)⌋₊ : ℝ)*g^2/h ≤
          variance (bose p.N (side p) (r p) p.β) (fun s => winding p.N (side p) s 0)

theorem assemble_move_supply (ha : AdapterConstructionStatement)
    (hlaw : SlabLawStatement) (hprob : SlabProbabilityStatement)
    (htables : TableValidityStatement) (hchecks : PairChecksBorelStatement)
    (hmass : MassBoundsStatement) (hins : SlabInsertionStatement) (hrows : NearbyRowsStatement)
    (hvuln : VulnerableTheoremStatement) (hparam : VulnerableParameterBridgeStatement)
    (hroutes : SFLean.Full.Routes.H5PackageStatement)
    (hmatching : MatchingModelBridgeStatement) (hanalytic : AnalyticModelBridgeStatement)
    (hrare : RareModelBridgeStatement) (hroute : RouteModelBridgeStatement)
    (hnum : SurgeryNumericsBridgeStatement) (hconstruct : CanonicalConstructionBridgeStatement)
    (hsurgery : ∀ S, SFLean.SkeletonB.ThmSurgeryStatementV2 S)
    (hmarkov : KernelMarkovBridgeStatement) (htransport : KernelTransportBridgeStatement)
    (hchi : ChiComparisonBridgeStatement) (hcycle : CyclicWindingStatement)
    (hgain : WindingGainBridgeStatement) : MoveSupplyStatement := by
  obtain ⟨A,hA⟩ := ha
  intro c hc p hp
  let B := A c p
  have hb : EncodingAgreement c p B := hA c hc p hp
  have hm := hmatching hlaw htables hchecks c hc p hp B hb
  have han := hanalytic hmass hins htables hrows c hc p hp B hb
  have hvp := hparam c hc p hp
  have hH : 0 < c.H := hc.1.1.1.2.2.1
  have hv := hvuln p hp.1 c.H hH c.p1 hvp.2.2.2 hvp.1 hvp.2.1 hvp.2.2.1 hp.2.2.2.2
  have hr := hrare c hc p hp hv B hb
  have hrt := hroute hroutes c hc p hp B hb
  have hn := hnum c hc p hp B hb
  have hrec : ∀ x, B.seed.embed (B.seed.exposed x) (B.seed.decode x) = x := by
    rcases hb with ⟨_,_,_,_,_,_,_,_,_,_,hrec,_⟩
    exact hrec
  have hg := hconstruct B.seed hm han hrec (surgeryRC c.toRouteChoice) p.K.val hrt
  have he := assemble_surgery_estimates c hc p hp B hb hm han hr hrt hn
    hg.1 hg.2 (hsurgery (model B)) hmarkov htransport hchi
  exact ⟨liftedQ B,he.1,hgain hcycle hprob c hc p hp B hb he.1 hg.2 he.2⟩

theorem assemble_scaled (hmove : MoveSupplyStatement) (hamp : OneSlabAmplificationAdapterStatement)
    (hcfg : ScaledNonemptyStatement) (hpc : PollockCeperleyStatement) : ScaledTheoremStatement := by
  intro c hc p hp
  have hC : 0 < Csharp c.toGroupChoice := hc.1.2.2.2.2.2.1
  have hD : 0 < D p := by linarith [hp.1.2.2.2.1]
  have hK : (0 : ℝ) < p.K.val := Nat.cast_pos.mpr p.K.property
  have hN : 0 < p.N := hp.1.2.1
  have hNr : (0 : ℝ) < p.N := Nat.cast_pos.mpr hN
  have hα : 0 < p.α := by have hh := hp.1.1.1; linarith [hp.1.2.2.2.2.1.1]
  have hr : 0 < r p := div_pos hα hD
  have hT : 0 < p.β.val⁻¹ := inv_pos.mpr p.β.property
  have hδ : 0 < 2*p.t.val := mul_pos (by norm_num) p.t.property
  have htime : 2*p.t.val < p.β.val := hp.1.2.2.2.2.2.2.1
  obtain ⟨Q,hQ,hint,hint',hgain⟩ := hmove c hc p hp
  have hh : 0 < Csharp c.toGroupChoice*D p^(-1/4 : ℝ)/p.K.val := by positivity
  have hv := hamp SFLean.Variance.prop_var_one_slab_final p hp.1 Q hQ.1 hQ.2.1 hQ.2.2.1
    (1/2) _ (by norm_num) hh hint hint' hgain hQ.2.2.2
  have hvar : (⌊p.β.val/(2*p.t.val)⌋₊ : ℝ)*p.K.val*D p^(1/4 : ℝ)/(4*Csharp c.toGroupChoice) ≤
      variance (bose p.N (side p) (r p) p.β) (fun s => winding p.N (side p) s 0) := by
    convert hv.2 using 1
    rw [show (-1/4 : ℝ) = -(1/4 : ℝ) by norm_num, Real.rpow_neg hD.le]
    field_simp
    <;> ring
  have hpc' : response p.N p.K.val (r p) p.β.val⁻¹ =
      p.β.val⁻¹*(p.K.val : ℝ)^2/(2*p.N)*
        variance (bose p.N (side p) (r p) p.β) (fun s => winding p.N (side p) s 0) := by
    have hx := (hpc p.N (side p).val (r p) p.β.val⁻¹ hN (side p).property hr hT
      (hcfg p hp.1) (side p).property hT).2.2.1
    have hβ : (⟨(p.β.val⁻¹)⁻¹,inv_pos.mpr hT⟩ : Duration) = p.β := Subtype.ext (inv_inv _)
    rw [hβ] at hx
    exact hx
  have hpower : D p^(1/4 : ℝ)*D p^(3/4 : ℝ) = D p := by
    rw [← Real.rpow_add hD]; norm_num
  have hDN : D p*(p.K.val : ℝ)^3 = p.N := by unfold D; field_simp
  have hfs : p.β.val⁻¹*⌊p.β.val/(2*p.t.val)⌋₊ /
      (8*Csharp c.toGroupChoice*D p^(3/4 : ℝ)) ≤ response p.N p.K.val (r p) p.β.val⁻¹ := by
    rw [hpc']
    calc
      _ = p.β.val⁻¹*(p.K.val : ℝ)^2/(2*p.N)*
          ((⌊p.β.val/(2*p.t.val)⌋₊ : ℝ)*p.K.val*D p^(1/4 : ℝ)/(4*Csharp c.toGroupChoice)) := by
        apply (div_eq_iff (by positivity : 8*Csharp c.toGroupChoice*D p^(3/4 : ℝ) ≠ 0)).2
        rw [← hDN]
        field_simp
        linear_combination -(8*(⌊p.β.val/(2*p.t.val)⌋₊ : ℝ)*p.β.val⁻¹)*hpower
      _ ≤ _ := mul_le_mul_of_nonneg_left hvar (by positivity)
  have hcount := SFLean.Skeleton.T_nbeta hT hδ (by simpa [one_div] using htime)
  simp only [one_div, inv_inv] at hcount
  refine ⟨hv.1,hvar,hfs,?_⟩
  calc
    _ = (1/(2*(2*p.t.val)))/(8*Csharp c.toGroupChoice*D p^(3/4 : ℝ)) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by simpa only [one_div] using hcount) (by positivity)

end SFLean.Full.Torus
