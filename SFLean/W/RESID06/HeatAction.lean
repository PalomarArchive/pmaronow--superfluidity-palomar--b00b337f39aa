module

public import SFLean.W.RESID06.Spectral
public import SFLean.W.RESID06.Kernel

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID06
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID06
open SFLean.Full.Thermal.Energy

theorem native_heat_weakEigenvector
    (q : SUPT.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    [CompleteSpace (nativeCarrier q J)]
    (K : Thermal.Sandwich.Hamiltonian (nativeCarrier q J) ℕ)
    (hK : Thermal.Sandwich.HeatRegular K) (hbasis : NativeEigenbasis q J W K)
    (e : ℝ) (u : Jet (energy q).geometry J)
    (hu : weakEigenvector (energy q).geometry (radius (energy q)) J
      (fieldOnCell W) e u) (t : ℝ) (ht : 0 < t) :
    (Thermal.Sandwich.heat K t
      ⟨u.1, scalar_mem_nativeCarrier q J u hu.1⟩).val =
      (Real.exp (-t * e) : ℂ) • u.1 := by
  let f : nativeCarrier q J := ⟨u.1, scalar_mem_nativeCarrier q J u hu.1⟩
  have he : Thermal.Sandwich.heat K t f = (Real.exp (-t * e) : ℂ) • f := by
    apply SDX036.heat_eigenvector K hK t ht f e
    intro k hne
    obtain ⟨v, hv, hs⟩ := hbasis k
    change inner ℂ (K.basis k).val u.1 = 0
    rw [← hs]
    exact weakEigenvector_inner_eq_zero hv hu hne
  exact congrArg Subtype.val he

theorem WeakFieldHeatActionStatement_of_residual
    (hpair : NativeFieldHeatPairingStatement) :
    SFLean.Full.Contrib.AFD08.WeakFieldHeatActionStatement := by
  intro hFK q hp J hJ hJN hn W hW e u hu
  let : IsClosed (nativeCarrier q J : Set (Scalar (energy q).geometry J)) :=
    Submodule.isClosed_topologicalClosure _
  let : CompleteSpace (nativeCarrier q J) := inferInstance
  obtain ⟨K, hK, hbasis⟩ := native_eigenbasis_exists q hp J hJ hn W hW
  let f : nativeCarrier q J := ⟨u.1, scalar_mem_nativeCarrier q J u hu.1⟩
  have htime : 0 < 1 / (2 * q.T.val) :=
    one_div_pos.mpr (mul_pos (by norm_num) q.T.property)
  have hscalar : (Thermal.Sandwich.heat K (1 / (2 * q.T.val)) f).val =
      (Real.exp (-e / (2 * q.T.val)) : ℂ) • u.1 := by
    have hs := native_heat_weakEigenvector q J W K hK hbasis e u hu _ htime
    have hexp : -(1 / (2 * q.T.val)) * e = -e / (2 * q.T.val) := by ring
    simpa only [hexp] using hs
  have hrep := native_heat_represents_of_pairing hpair hFK q hp J hJ hJN hn W hW
    K hK hbasis f
  rw [hscalar] at hrep
  filter_upwards [hrep, Lp.coeFn_smul (Real.exp (-e / (2 * q.T.val)) : ℂ) u.1]
    with X hX hs
  exact hX.symm.trans hs

theorem FieldRowsStatement_of_residual (hpair : NativeFieldHeatPairingStatement) :
    SFLean.Full.Contrib.AFD.FieldRowsStatement :=
  AFD08.FieldRowsStatement_of_residual (WeakFieldHeatActionStatement_of_residual hpair)

end SFLean.Full.W.RESID06
