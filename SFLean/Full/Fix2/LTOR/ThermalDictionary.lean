module

public import SFLean.Full.Torus.UpstreamContracts
public import SFLean.Full.Fix2.LTOR.SamplingNodes

@[expose] public section

/-! Exact source-chart dictionary obligations for the proved local package. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def localParametersV2 (p : SlabParams) (H : ℝ) : SFLean.Full.ThermalLocal.Parameters :=
  ⟨D p,p.α,p.t.val,p.sc.b0,p.sc.Creg,p.sc.ℓ,p.sc.θ0,H⟩

def localAnchorV2 (p : SlabParams) (v : Cell p) : SFLean.Full.ThermalLocal.Point :=
  fun c => (v c).val

/-- Both sides use the full mesh and the same source cell. -/
def ThermalCertificateDictionaryStatementV2 : Prop :=
  ∀ p, standing p → ∀ H > 0, ∀ s, validSample p s → ∀ v,
    certificate p H v s ↔
      SFLean.Full.ThermalLocal.certificate (side p) (localParametersV2 p H) v s.2.2

def ThermalSourceRowsDictionaryStatementV2 : Prop :=
  ∀ p, standing p → ∀ H > 0, ∀ s, validSample p s → ∀ v,
    sourceRows p s v = SFLean.Full.ThermalLocal.eligibleLabels (side p)
      (localParametersV2 p H) v s.2.2

/-- Useful labels are transported in the source chart, including wrapped targets. -/
def ThermalUsefulRowsDictionaryStatementV2 : Prop :=
  ∀ p, standing p → ∀ H > 0, ∀ s, validSample p s → ∀ v,
    SFLean.Full.ThermalLocal.usefulLabels (side p) (localParametersV2 p H)
      v (localAnchorV2 p v) s.2.2 ⊆ usefulRowsV2 p s v

def ThermalStartCountDictionaryStatementV2 : Prop :=
  ∀ p, standing p → ∀ s, validSample p s → ∀ v,
    (SFLean.Full.ThermalLocal.starts (side p)
      (SFLean.Full.ThermalLocal.cellCenter (side p) v) (s.2.2 zeroTime)).card =
      occupancy p (initial p s) v

def ThermalRowsDictionaryStatementV2 : Prop :=
  ThermalSourceRowsDictionaryStatementV2 ∧ ThermalUsefulRowsDictionaryStatementV2 ∧
    ThermalStartCountDictionaryStatementV2

def ThermalLocalDictionaryStatementV2 : Prop :=
  ThermalCertificateDictionaryStatementV2 ∧ ThermalRowsDictionaryStatementV2

def ThermalLocalBridgeStatementV2 : Prop :=
  ThermalLocalDictionaryStatementV2 → SFLean.Full.ThermalLocal.LocalPackageStatement →
    ∀ s, SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s →
      DeterministicUsefulnessStatementV2 (spatialFromSpec s)

theorem inCell_iff_local_cell_v2 (p : SlabParams) (hp : standing p) (v : Cell p)
    (x : Torus (side p)) : inCell p v x ↔
      x ∈ SFLean.Full.ThermalLocal.cell (side p) (SFLean.Full.ThermalLocal.cellCenter (side p) v) := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hK : (1 : ℝ) ≤ (side p).val := by
    change (1 : ℝ) ≤ p.K.val
    exact_mod_cast (Nat.succ_le_of_lt p.K.property)
  constructor
  · intro hx c
    obtain ⟨u,hu,he⟩ := hx c
    have hrange : u ∈ Ico (-(side p).val/2) (-(side p).val/2+(side p).val) :=
      ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hsub : x c-(((v c).val : ℝ) : AddCircle (side p).val) = (u : AddCircle (side p).val) := by
      rw [he,AddCircle.coe_add]
      abel
    change ((AddCircle.equivIco (side p).val (-(side p).val/2))
      (x c-(((v c).val : ℝ) : AddCircle (side p).val))).val ∈ Ico (-1/2:ℝ) (1/2)
    rw [hsub,AddCircle.equivIco_coe_eq hrange]
    simpa only [neg_div] using hu
  · intro hx c
    let u := ((AddCircle.equivIco (side p).val (-(side p).val/2))
      (x c-(((v c).val : ℝ) : AddCircle (side p).val))).val
    refine ⟨u,?_,?_⟩
    · simpa only [u,SFLean.Full.ThermalLocal.cellCenter,Fin.val_eq_val,neg_div] using hx c
    · have he : (u : AddCircle (side p).val) =
          x c-(((v c).val : ℝ) : AddCircle (side p).val) := AddCircle.coe_equivIco
      rw [AddCircle.coe_add,he]
      abel

theorem thermal_start_count_dictionary_v2 : ThermalStartCountDictionaryStatementV2 := by
  intro p hp s hs v
  change (SFLean.Full.ThermalLocal.starts (side p)
    (SFLean.Full.ThermalLocal.cellCenter (side p) v) (s.2.2 zeroTime)).card =
      (Finset.univ.filter (fun i => inCell p v (initial p s i))).card
  congr 1
  ext i
  simp only [SFLean.Full.ThermalLocal.starts,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (inCell_iff_local_cell_v2 p hp v (initial p s i)).symm

theorem assemble_thermal_dictionary_v2 (hcertificate : ThermalCertificateDictionaryStatementV2)
    (hsource : ThermalSourceRowsDictionaryStatementV2)
    (huseful : ThermalUsefulRowsDictionaryStatementV2)
    (hstarts : ThermalStartCountDictionaryStatementV2) : ThermalLocalDictionaryStatementV2 :=
  ⟨hcertificate,hsource,huseful,hstarts⟩

theorem spec_local_conditions_v2 (s : SFLean.Full.Challenge.Stiffness.SpatialData)
    (h : SFLean.Full.Challenge.Stiffness.NumericalLocalConditions s) :
    SpatialLocalConditionsV2 (spatialFromSpec s) := by
  rcases h with ⟨ha,he,he1,hθ,hθe,hb,hb1,hC⟩
  have hCp : (0 : ℝ) < s.Creg := by
    have hth := SFLean.Full.ThermalLocal.threshold_positive
    change 1 < SFLean.Full.ThermalLocal.regularityThreshold at hth
    change SFLean.Full.ThermalLocal.regularityThreshold ≤ s.Creg at hC
    linarith
  exact ⟨⟨ha,he,hθ,hθe,⟨hb,hb1⟩,hCp⟩,he1,hC⟩

theorem standing_two_rows_v2 (p : SlabParams) (h : standing p) : 1 < p.N := by
  have hK : (1 : ℝ) ≤ p.K.val := by exact_mod_cast p.K.property
  have hpow : (1 : ℝ) ≤ (p.K.val : ℝ)^3 := one_le_pow₀ hK
  have hNr : (2 : ℝ)*(p.K.val : ℝ)^3 < p.N := by
    have hd := h.2.2.2.1
    change 2 < (p.N : ℝ)/(p.K.val : ℝ)^3 at hd
    exact (lt_div_iff₀ (by positivity)).1 hd
  have hn : (1 : ℝ) < p.N := by linarith
  exact_mod_cast hn

theorem thermal_local_bridge_v2 : ThermalLocalBridgeStatementV2 := by
  intro hdict hpackage s hn hsc H hH
  let sc := spatialFromSpec s
  rcases hsc.1 with ⟨ha,hell,hθ,hθe,hb,hC⟩
  rcases hpackage with ⟨_,_,_,_,_,_,_,huse,_⟩
  obtain ⟨tb,htb,htb1,hU⟩ := huse sc.ℓ sc.b0 (sc.α0/2) (2*sc.α0) H sc.Creg
    hell hb.1 (by linarith) (by linarith) hH hsc.2.2
  refine ⟨tb,⟨htb,htb1⟩,?_⟩
  intro t ht
  obtain ⟨D0,hD0,hD⟩ := hU t ht.1 ht.2
  refine ⟨max D0 3,lt_of_lt_of_le (by norm_num : (2 : ℝ) < 3) (le_max_right _ _),?_⟩
  intro p hp hpsc hpt hden sample hsample v hcert
  have hN : 1 < p.N := standing_two_rows_v2 p hp
  let : Nontrivial (Fin p.N) := Fin.nontrivial_iff_two_le.mpr hN
  have hK : (50 : ℝ) < (side p).val := by
    change (50 : ℝ) < p.K.val
    have hpk := hp.2.2.1
    exact_mod_cast (show 50 < p.K.val by omega)
  have hα := hp.2.2.2.2.1
  rw [hpsc] at hα
  have hθle : sc.θ0 ≤ sc.ℓ/6 := by linarith
  have hL := hD (D p) p.α ((le_max_left _ _).trans hden) hα.1 hα.2
    p.N p.K.val (side p) hK sc.θ0 hθle v (localAnchorV2 p v) (by rfl) sample.2.2
  have hcert' := (hdict.1 p hp H hH sample hsample v).mp hcert
  have hpars : localParametersV2 p H =
      ⟨D p,p.α,t,sc.b0,sc.Creg,sc.ℓ,sc.θ0,H⟩ := by
    simp only [localParametersV2,hpsc,hpt,sc]
  rw [← hpars] at hL
  have hcon := hL hcert'
  have hrows := hdict.2.1 p hp H hH sample hsample v
  have huseful := hdict.2.2.1 p hp H hH sample hsample v
  have hstart := hdict.2.2.2 p hp sample hsample v
  have hcard : ((SFLean.Full.ThermalLocal.usefulLabels (side p) (localParametersV2 p H)
      v (localAnchorV2 p v) sample.2.2).card : ℝ) ≤ (usefulRowsV2 p sample v).card := by
    exact_mod_cast Finset.card_le_card huseful
  refine ⟨?_,?_,?_⟩
  · simpa only [hrows,localParametersV2] using hcon.1
  · have hh := hcon.2.1.trans hcard
    rw [hrows]
    convert hh using 1 <;> norm_num
  · simpa only [localParametersV2,hstart] using hcon.2.2.2

end SFLean.Full.Fix2.LTOR
