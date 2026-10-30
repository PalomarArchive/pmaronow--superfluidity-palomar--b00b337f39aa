module

public import SFLean.Full.Contrib.UFK.Instances
public import SFLean.W.RELNC.S01
public import SFLean.W.CRM06.Coordinates
public import SFLean.W.CFD23.Kernel
public import SFLean.W.RESID310.Coordinates
public import SFLean.W.AMM18.NativeInjective
public import SFLean.Full.Contrib.RESID311.Model
public import SFLean.W.FOX003.DiagonalBounds
public import SFLean.W.CMM.OpenDomains

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK
open Contrib.UFK

theorem rates13_pos {N : ℕ} {κ : Operators.Direction N → ℝ} (h : Rates13 κ) :
    ∀ p, 0 < κ p := by
  intro p
  rcases h p with h | h <;> rw [h] <;> norm_num

theorem rates13_unit (N : ℕ) : Rates13 (N := N) (fun _ => 1) :=
  fun _ => Or.inl rfl

theorem containerHeatKernel_from_basis (_h : BasisStatement) :
    Fix2.OP.ContainerHeatKernelStatementV2 :=
  RELNC.ContainerHeatKernelStatementV2_holds

theorem rates13_flat {N C : ℕ} (σ : Thermal.Sandwich.Assignment N C) :
    Rates13 (WSFK.flatRates σ) := by
  intro p
  change Thermal.Sandwich.kineticCoefficient 3 σ p.1 = 1 ∨
    Thermal.Sandwich.kineticCoefficient 3 σ p.1 = 3
  cases h : σ p.1 <;> simp [Thermal.Sandwich.kineticCoefficient, h]

theorem rates13_periodic {N C : ℕ} (σ : Thermal.Sandwich.Assignment N C) :
    Rates13 (Contrib.RESID311.rates σ) := by
  intro p
  change Thermal.Sandwich.kineticCoefficient 3 σ p.1 = 1 ∨
    Thermal.Sandwich.kineticCoefficient 3 σ p.1 = 3
  cases h : σ p.1 <;> simp [Thermal.Sandwich.kineticCoefficient, h]

theorem labelled_allowed_bounded (U : Set Thermal.Energy.Point)
    (hb : Bornology.IsBounded U) (r : ℝ) (j : ℕ) :
    Bornology.IsBounded (Thermal.Energy.allowed (.container U) r j univ) := by
  apply (Bornology.IsBounded.pi (fun _ : Fin j => hb)).subset
  intro X hX i _
  exact (hX.1 i).1

theorem crm_flat_bounded (U : Set Thermal.Energy.Point)
    (hb : Bornology.IsBounded U) (r : ℝ) (j : ℕ) :
    Bornology.IsBounded (Contrib.CRM.flatDomain U r j) :=
  (CRM06.flatEquiv j).toContinuousLinearMap.lipschitzWith.isBounded_image
    (labelled_allowed_bounded U hb r j)

theorem coordinate_bounded (q : Contrib.SUPC.Job)
    (hp : Thermal.Energy.parametersValid (Contrib.CFD.energy q)) (r : ℝ) (j : ℕ) :
    Bornology.IsBounded (CFD23.coordinateDomain q r j) := by
  have hb := (DEDUP01.configAmbient j).toContinuousLinearMap.lipschitzWith.isBounded_image
    (labelled_allowed_bounded _ hp.1.1.2.1 r j)
  convert hb using 1
  ext X
  simp only [CFD23.coordinateDomain, mem_preimage, mem_image]
  constructor
  · intro hX
    exact ⟨(DEDUP01.configAmbient j).symm X, hX,
      (DEDUP01.configAmbient j).apply_symm_apply X⟩
  · rintro ⟨Y, hY, rfl⟩
    change (DEDUP01.configAmbient j).symm (DEDUP01.configAmbient j Y) ∈ _
    rwa [(DEDUP01.configAmbient j).symm_apply_apply]

theorem color_flat_bounded (a : Contrib.CMM.Application) (ha : a.Valid)
    (U : Set Defs.Paths.R3) (hgeo : a.q.geometry = .container U)
    (σ : Thermal.Sandwich.Assignment a.q.N (a.nstar + 1)) :
    Bornology.IsBounded (RESID310.flatAllowed a σ) := by
  let A := a.geometry.originalRegion ∪ ⋃ n, a.geometry.region n
  have hg := CMM.ContainerGeometryStatement_holds a ha U hgeo
  have hb : Bornology.IsBounded A :=
    hg.2.2.2.2.2.2.2.2.2.2.2.isBounded.subset subset_closure
  have hs : Bornology.IsBounded (Thermal.Sandwich.colorAllowed a.geometry σ) := by
    apply (Bornology.IsBounded.pi (fun _ : Fin a.q.N => hb)).subset
    intro X hX i _
    cases h : σ i with
    | none => exact Or.inl (hX.1 i h)
    | some n => exact Or.inr (mem_iUnion.mpr ⟨n, hX.2.2 i n h⟩)
  have him := (RESID310.flatten a.q.N).toContinuousLinearMap.lipschitzWith.isBounded_image hs
  convert him using 1
  ext X
  simp only [RESID310.flatAllowed, mem_preimage, mem_image]
  constructor
  · intro hX
    exact ⟨RESID310.unflatten a.q.N X, hX,
      (RESID310.unflatten a.q.N).symm_apply_apply X⟩
  · rintro ⟨Y, hY, rfl⟩
    change RESID310.unflatten a.q.N ((RESID310.unflatten a.q.N).symm Y) ∈ _
    rwa [(RESID310.unflatten a.q.N).apply_symm_apply]

end SFLean.Full.W.UFK
