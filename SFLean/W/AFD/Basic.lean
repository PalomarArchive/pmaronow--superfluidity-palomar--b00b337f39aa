module

public import SFLean.Full.Contrib.AFD.Penalty
public import SFLean.W.THW003.Identification
public import SFLean.W.THW010.Spectralization
public import SFLean.W.THW045.CellEnergy
public import SFLean.W.THW046.NearEnergy
public import SFLean.W.THW063.Count
public import SFLean.W.THW068.Counterexample
public import SFLean.W.THW071.ColorSectorIsometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Thermal.Energy

theorem ParameterDictionaryStatement_holds :
    SFLean.Full.Contrib.AFD.ParameterDictionaryStatement := by
  intro s hs q hq
  have ha : 0 < q.alpha := by
    have h0 := hs.1.1
    have h1 := hq.2.2.1
    linarith
  have hp : parametersValid (energy q) :=
    parametersValid_of_geometry _
      ⟨⟨q.K.val, hq.1, rfl⟩, pow_pos (SUPT.length q).property 3⟩ hq.2.1 ha q.T.property
  refine ⟨hp, ⟨hq.2.2.1, hq.2.2.2.1⟩, ?_⟩
  exact ⟨lt_of_lt_of_le (by norm_num) hq.2.2.2.2.2.1, hq.2.2.2.2.1⟩

theorem TorusJetDictionaryStatement_holds :
    SFLean.Full.Contrib.AFD.TorusJetDictionaryStatement :=
  THW003.TorusJetIdentificationStatement_holds

theorem VacuumStatement_holds : SFLean.Full.Contrib.AFD.VacuumStatement := by
  intro q
  exact ⟨THW068.vacuumVector _, THW068.vacuumVector_domain _ _,
    THW068.vacuumVector_norm _, by simp [kinetic, Direction]⟩

theorem ColorIsometryStatement_holds : SFLean.Full.Contrib.AFD.ColorIsometryStatement :=
  THW071.ColorSectorIsometryStatement_holds

theorem DensitySpectralizationStatement_holds :
    SFLean.Full.Contrib.AFD.DensitySpectralizationStatement :=
  THW010.DensitySpectralizationStatement_holds

theorem ColorCountStatement_holds : SFLean.Full.Contrib.AFD.ColorCountStatement :=
  THW063.ColorCountStatement_holds

theorem CellEnergyStatement_holds : SFLean.Full.Contrib.AFD.CellEnergyStatement :=
  THW045.CellEnergyStatement_holds

theorem NearEnergyStatement_holds : SFLean.Full.Contrib.AFD.NearEnergyStatement :=
  THW046.NearEnergyStatement_holds

theorem ScalarSquareStatement_holds : SFLean.Full.Contrib.AFD.ScalarSquareStatement :=
  Fix2.THM1.squareCompletion_v2

theorem OutsideDecrementStatement_holds :
    SFLean.Full.Contrib.AFD.OutsideDecrementStatement := by
  intro p C hu J hJ j hj W hW
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ J := by omega
    have hs := hu (J-j) (by omega) (by omega) W hW
    have hi := ih hj'
    have he : J-j-1 = J-(j+1) := by omega
    rw [he] at hs
    push_cast
    nlinarith

theorem fieldOnCell_small (q : SUPT.Job) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native q).geometry W) :
    smallField (fieldOnCell W) :=
  ⟨hW.1.comp (WithLp.measurable_toLp 2 Point), fun x => hW.2.1 (WithLp.toLp 2 x)⟩

theorem basis_of_weak (q : SUPT.Job) (e : SpectralWitness (energy q).geometry)
    (he : WeakEigenbasisStatement (energy q) e)
    (hi : Thermal.Energy.MinmaxIdentificationStatement (energy q) e) :
    ∃ d : ThermalData (energy q).geometry, MinmaxBasisStatement (energy q) d ∧
      Fix2.THM1.VacuumNormalizationStatementV2 (energy q) d := by
  obtain ⟨u, hu, hn, hk⟩ := VacuumStatement_holds q
  let d : ThermalData (energy q).geometry :=
    ⟨fun j W k => if h : j = 0 then h.symm ▸ u else e.vector j W k⟩
  refine ⟨d, ?_, ?_⟩
  · intro j hj hne W hW
    have hd : d.eigenjet j W = e.vector j W := by
      funext k
      simp [d, Nat.ne_of_gt hj]
    rw [hd]
    have hid := hi he j hj hne W hW
    obtain ⟨_, _, hon, hspan, hvec⟩ := he j hj hne W hW
    refine ⟨fun k => ?_, ?_, hon, hspan⟩
    · rw [hid k]
      simp
    · intro k
      simpa only [hid k, EReal.toReal_coe] using hvec k
  · intro W _
    simpa [d] using And.intro hu (And.intro hn hk)

end SFLean.Full.W.AFD
