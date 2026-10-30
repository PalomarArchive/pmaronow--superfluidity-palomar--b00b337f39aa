module

public import SFLean.Full.Contrib.CC01.Model.Row.GibbsRow
public import SFLean.Full.Contrib.CC01.Model.Row.BridgeReference

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local SFLean.Surgery

theorem permitted_matching_measure {I J P : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [MeasurableSpace P]
    (F : Fiber I J P) (hF : FiberLaws F) (τ : I ≃ J) :
    ∀ᵐ ω ∂F.M τ, ∀ i, ω i ∈ F.permitted i (τ i) := by
  apply (withDensity_absolutelyContinuous (F.pathMeasure τ) (F.Φ Finset.univ)).ae_le
  letI (i : I) : IsFiniteMeasure (F.K i (τ i)) := hF.1 i (τ i)
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ := fun j => F.K j (τ j))).eventually
    (mem_ae_iff.mpr (hF.2.2.1 i (τ i)))

def fiberEndpoints (d : Context) (E : Exposed d.parameters)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (i : ↥(Concrete.rowSet d.parameters E)) : R3 × R3 :=
  (E.1.1 i.val,E.1.2 (τ i).val)

def fiberRowTest (d : Context) (E : Exposed d.parameters)
    (i : ↥(Concrete.rowSet d.parameters E)) (f : (R3 × R3) × Path → ℝ≥0∞)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (ω : ↥(Concrete.rowSet d.parameters E) → Path) : ℝ≥0∞ :=
  f (fiberEndpoints d E τ i,ω i)

def fiberRowBridgeTest (d : Context) (E : Exposed d.parameters)
    (i : ↥(Concrete.rowSet d.parameters E)) (f : (R3 × R3) × Path → ℝ≥0∞)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (_ω : ↥(Concrete.rowSet d.parameters E) → Path) : ℝ≥0∞ :=
  ∫⁻ w, f (fiberEndpoints d E τ i,w) ∂boundedRowKernel d.duration (fiberEndpoints d E τ i)

theorem physical_gibbsRow_domination (hLocal : Local.PackageStatement)
    (d : Context) (hd : d.ready) (E : Exposed d.parameters) (hE : attained d.parameters E)
    (τ : ↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E))
    (i : ↥(Concrete.rowSet d.parameters E))
    (hx : crossed (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) i (τ i))
    (ω : ↥(Concrete.rowSet d.parameters E) → Path)
    (hω : ∀ j, ω j ∈ permitted d.parameters E j.val (τ j).val) :
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) •
      normalize (gibbsRow (Concrete.localFiber d.parameters E) τ i ω) ≤
        boundedRowKernel d.duration (fiberEndpoints d E τ i) := by
  have heq : gibbsRow (Concrete.localFiber d.parameters E) τ i ω =
      checkedRow d E τ i (Finset.univ.erase i) ω := by
    unfold gibbsRow checkedRow Concrete.localFiber
    congr 1
    ext w
    simp only [Set.mem_setOf_eq, Finset.mem_erase, Finset.mem_univ, and_true]
  have hnear : dist (fiberEndpoints d E τ i).1 (fiberEndpoints d E τ i).2 ≤ 40 :=
    crossed_endpoint_distance hLocal d hd E hE i (τ i) hx
  rw [heq, boundedRowKernel_of_near d.duration (fiberEndpoints d E τ i) hnear]
  exact checkedRow_domination hLocal d hd E hE τ i hx (Finset.univ.erase i)
    (Finset.notMem_erase i _) ω (fun j _ => hω j)

theorem physical_gibbs_mean_row_le (hLocal : Local.PackageStatement)
    (d : Context) (hd : d.ready) (E : Exposed d.parameters) (hE : attained d.parameters E)
    (i : ↥(Concrete.rowSet d.parameters E))
    (g : (↥(Concrete.rowSet d.parameters E) ≃ ↥(Concrete.slotSet d.parameters E)) →
      (↥(Concrete.rowSet d.parameters E) → Path) → ℝ≥0∞)
    (hg : ∀ τ, Measurable (g τ))
    (hind : ∀ τ ω w, g τ (Function.update ω i w) = g τ ω)
    (hx : ∀ τ ω, g τ ω ≠ 0 →
      crossed (SFLean.Full.Routes.surgeryGeom 0) (Concrete.localRows d E) i (τ i))
    (f : (R3 × R3) × Path → ℝ≥0∞) (hf : Measurable f) :
    ENNReal.ofReal (lowerRowMass d.choices.t.val/2) *
        (Concrete.localFiber d.parameters E).mean (fun τ ω => g τ ω * fiberRowTest d E i f τ ω) ≤
      (Concrete.localFiber d.parameters E).mean
        (fun τ ω => g τ ω * fiberRowBridgeTest d E i f τ ω) := by
  apply gibbs_mean_weighted_row_le _ (Concrete.localFiber_laws d.parameters E) i g hg hind
    _ ENNReal.ofReal_ne_top (fun τ => boundedRowKernel d.duration (fiberEndpoints d E τ i))
    (f := fun τ w => f (fiberEndpoints d E τ i,w))
  · intro τ
    filter_upwards [permitted_matching_measure _ (Concrete.localFiber_laws d.parameters E) τ] with ω hω
    intro hnon
    exact physical_gibbsRow_domination hLocal d hd E hE τ i (hx τ ω hnon) ω hω
  · intro τ
    exact hf.comp (measurable_const.prodMk measurable_id)

end SFLean.Full.Contrib.CC01.Model.Row
