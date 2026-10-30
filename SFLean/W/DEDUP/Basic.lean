module

public import SFLean.Full.Contrib.ARM.Glue
public import SFLean.Full.Contrib.ACAL.Close
public import SFLean.W.AFD.Nonzero
public import SFLean.W.AFD.Glue

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.DEDUP
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Energy

theorem WeakBasisStatement_of_arm (h : ARM.TorusWeakBasisStatement) :
    AFD.WeakBasisStatement := by
  intro _ q hp
  exact h q hp

theorem TorusWeakBasisStatement_of_afd (h : AFD.WeakBasisStatement) :
    ARM.TorusWeakBasisStatement := by
  intro q hp
  exact h SFLean.Full.W.AFD.TorusJetDictionaryStatement_holds q hp

theorem WeakBasisStatement_of_acal (h : ACAL.WeakBasisStatement) :
    AFD.WeakBasisStatement := by
  intro _ q _
  exact h (AFD.energy q)

theorem MinmaxIdentificationStatement_holds : AFD.MinmaxIdentificationStatement := by
  intro q _ e
  exact SFLean.Full.W.THX001.MinmaxIdentificationStatement_holds (AFD.energy q) e

theorem TorusHeatComparisonStatement_of_afd (h : AFD.HeatComparisonStatement) :
    ARM.TorusHeatComparisonStatement := by
  obtain ⟨C, hC, hh⟩ := h
  exact ⟨C, hC, fun q hp => hh _ hp.1 hp.2.2.2.1⟩

theorem HeatComparisonStatement_of_afd (h : AFD.HeatComparisonStatement) :
    ACAL.HeatComparisonStatement := h

theorem GibbsStateStatement_of_acal (h : ACAL.GibbsStateStatement) :
    AFD.GibbsStateStatement := by
  intro _ q d
  exact h (AFD.energy q) d

theorem GibbsEqualityStatement_of_acal (h : ACAL.GibbsEqualityStatement) :
    AFD.GibbsEqualityStatement := by
  intro q d
  exact h (AFD.energy q) d

theorem NormalizedInsertionStatement_of_afd (h : AFD.NormalizedInsertionStatement) :
    ACAL.NormalizedInsertionStatement := h

theorem NormalizedInsertionStatement_of_acal (h : ACAL.NormalizedInsertionStatement) :
    AFD.NormalizedInsertionStatement := h

theorem FourierFramesStatement_of_afd (h : AFD.FourierFrameStatement)
    (he : AFD.FrameEnergyStatement) : ACAL.FourierFramesStatement := by
  intro hn
  exact h hn he

theorem NonzeroSectorsStatement_holds : ACAL.NonzeroSectorsStatement :=
  SFLean.Full.W.AFD.NonzeroSectorsStatement_holds

theorem FrameTraceStatement_of_acal (h : ACAL.InsertionTraceStatement)
    (hb : ACAL.WeakBasisStatement) : AFD.FrameTraceStatement := by
  intro q
  exact h hb (AFD.energy q)

theorem FrameTraceStatement_of_afd (h : AFD.FrameTraceStatement) :
    ARM.FrameTraceStatement := by
  intro _ _ q hp _ _ n E v _ f Cins Cframe hC hf he
  exact h q hp (n+1) (fun _ => 0) f Cins Cframe (by omega)
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩ hC hf he

theorem PositivePermutationStatement_of_acal (h : ACAL.PositivePermutationStatement)
    (hb : ACAL.WeakBasisStatement) : AFD.PositivePermutationStatement := by
  intro hfk htr q
  exact h hb hfk htr (AFD.energy q)

theorem ColorSpectralStatement_of_acal (h : ACAL.ColorSpectralizationStatement) :
    AFD.ColorSpectralStatement := by
  intro _ _ q hp
  exact h (AFD.energy q) hp

theorem ColorKineticStatement_of_acal (h : ACAL.ColorEnergyStatement) :
    AFD.ColorKineticStatement := by
  intro q hp J O m sigma l hm hs hk hl hv
  exact ((SFLean.Full.W.THW061.colorEnergy_iff_balances _).mp (h _ hp)
    J O m sigma l hm hs hk hl hv).1

theorem ColorFieldStatement_of_acal (h : ACAL.ColorEnergyStatement) :
    AFD.ColorFieldStatement := by
  intro q hp J O m sigma l hm hs hk hl hv
  exact ((SFLean.Full.W.THW061.colorEnergy_iff_balances _).mp (h _ hp)
    J O m sigma l hm hs hk hl hv).2

theorem ColorEntropyStatement_of_acal (h : ACAL.ColorEntropyStatement) :
    AFD.ColorEntropyStatement := by
  intro hssa _ q hp _
  exact h hssa (AFD.energy q) hp

theorem ShellMasksStatement_of_afd (h : AFD.ShellMasksStatement) :
    ACAL.ShellMasksStatement := h

theorem LatticeWeightsStatement_of_afd (h : AFD.LatticeWeightsStatement) :
    ACAL.LatticeWeightsStatement := h

theorem ShellAverageStatement_of_afd (h : AFD.ShellAveragingStatement) :
    ACAL.ShellAverageStatement := fun _ => h

theorem SquareCompletionStatement_of_afd (h : AFD.ExpectedSquareStatement) :
    ACAL.SquareCompletionStatement := by
  intro hl
  exact h hl SFLean.Full.W.AFD.ScalarSquareStatement_holds

theorem slabCount_eq_starts (q : SUPT.Job) (v : Fin 3 → Fin q.K.val)
    (X : Config q.N) :
    Thermal.Slab.count (SUPT.native q).geometry (ACAL.site v) (AFD.configEquiv q.N X) =
      (SFLean.Full.Challenge.V2.Stiffness.Thermal.starts (SUPT.length q)
        (SFLean.Full.Challenge.V2.Stiffness.Thermal.cellCenter (SUPT.length q) v)
        (ACAL.projectConfiguration q X)).card := by
  classical
  apply congrArg Finset.card
  ext i
  simp only [SFLean.Full.Challenge.V2.Stiffness.Thermal.starts,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change Thermal.Slab.inCell (.torus (SUPT.length q)) (ACAL.site v)
    (WithLp.toLp 2 (X i)) ↔ _
  simp [Thermal.Slab.inCell, ACAL.site, ACAL.projectConfiguration,
    SFLean.Full.Challenge.V2.Stiffness.Thermal.cellCenter,
    SFLean.Full.Challenge.V2.Stiffness.Thermal.cell, AddCircle.equivIco,
    ← QuotientAddGroup.mk_sub]

theorem CellDictionaryStatement_of_afd (h : AFD.CellDictionaryStatement) :
    ACAL.CellDictionaryStatement := by
  intro q hK v X
  have hl : Thermal.Slab.latticeSet (SUPT.native q).geometry {ACAL.site v} := by
    intro u hu c
    have hu' : u = ACAL.site v := Finset.mem_singleton.mp hu
    subst u
    constructor
    · exact Int.natCast_nonneg _
    · change ((v c).val : ℝ) < (q.K.val : ℝ)
      exact_mod_cast (v c).isLt
  have hc := (h q hK q.N {ACAL.site v} hl).2 X
  have he : Thermal.Slab.count (SUPT.native q).geometry (ACAL.site v)
      (AFD.configEquiv q.N X) =
      cellCount (AFD.energy q).geometry Finset.univ (ACAL.site v) X := by
    have hc' : (Thermal.Slab.count (SUPT.native q).geometry (ACAL.site v)
        (AFD.configEquiv q.N X) : ℝ) =
        (cellCount (AFD.energy q).geometry Finset.univ (ACAL.site v) X : ℝ) := by
      simpa [Thermal.Spatial.cellTotal] using hc
    exact_mod_cast hc'
  exact he.symm.trans (slabCount_eq_starts q v X)

end SFLean.Full.W.DEDUP
