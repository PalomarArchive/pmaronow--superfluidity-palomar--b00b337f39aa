module

public import SFLean.Full.Operators.Foundation
public import OAI.Analysis.HardSphere.FormDomain.DirichletScalarInjective
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.Operators.Fix.Reuse.OPW007

open SFLean.Full.Operators

/-- The named circle law has the donor's Lebesgue normalization. -/
theorem circleLaw_eq_donor (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq_donor (N : ℕ) (L : Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq_donor]
  rfl

/-- Change the named measure without changing an L² equivalence class. -/
def l2MeasureEquiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (h : μ = ν) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ _

theorem l2MeasureEquiv_toLp {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) {f : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    l2MeasureEquiv μ ν h (hf.toLp f) = hg.toLp f := by
  subst ν
  rfl

def scalarTransport (N : ℕ) (L : Length) :
    TorusL2 N L ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 N L :=
  l2MeasureEquiv _ _ (torusLaw_eq_donor N L)

def donorJet {N : ℕ} {L : Length} (u : TorusJet N L) : OAI.HardSphere.Jet N L :=
  (scalarTransport N L (scalar u), fun p => scalarTransport N L (gradient u p))

theorem continuous_donorJet (N : ℕ) (L : Length) :
    Continuous (donorJet : TorusJet N L → OAI.HardSphere.Jet N L) := by
  exact ((scalarTransport N L).continuous.comp (PiLp.continuous_apply 2 _ none)).prodMk
    (continuous_pi fun p =>
      (scalarTransport N L).continuous.comp (PiLp.continuous_apply 2 _ (some p)))

/-- Symmetric smooth jets are in particular donor smooth jets. -/
theorem donorJet_mem_smooth {N : ℕ} {L : Length} {a : ℝ} {u : TorusJet N L}
    (hu : u ∈ torusSmoothJets N L a) :
    donorJet u ∈ Set.range (OAI.HardSphere.SmoothTest.jet (N := N) (L := L) (a := a)) := by
  rcases hu with ⟨f, hf, hc, hs, _hperm, h0, hg, rfl⟩
  have h0' : MemLp f 2 (MeasureSpace.volume : Measure (Configuration N L)) := by
    simpa only [torusLaw_eq_donor] using h0
  have hg' : ∀ p, MemLp (OAI.HardSphere.coordDerivative N L f p) 2
      (MeasureSpace.volume : Measure (Configuration N L)) := by
    intro p
    change MemLp (torusDerivative N L f p) 2
      (MeasureSpace.volume : Measure (Configuration N L))
    rw [← torusLaw_eq_donor N L]
    exact hg p
  let g : OAI.HardSphere.SmoothTest N L a :=
    { toFun := f
      smooth := hf
      compact := hc
      support_allowed := fun X hX i j hij => hs hX i j (ne_of_lt hij)
      memLp := h0'
      partial_memLp := hg' }
  refine ⟨g, ?_⟩
  apply Prod.ext
  · exact (l2MeasureEquiv_toLp (torusLaw_eq_donor N L) h0 h0').symm
  · funext p
    exact (l2MeasureEquiv_toLp (torusLaw_eq_donor N L) (hg p) (hg' p)).symm

theorem donorJet_mem_dirichlet {N : ℕ} {L : Length} {a : ℝ} {u : TorusJet N L}
    (hu : u ∈ torusFormDomain N L a) :
    donorJet u ∈ OAI.HardSphere.dirichletDomain N L a := by
  exact map_mem_closure (continuous_donorJet N L) hu fun _ h => donorJet_mem_smooth h

theorem donorJet_injective (N : ℕ) (L : Length) :
    Function.Injective (donorJet : TorusJet N L → OAI.HardSphere.Jet N L) := by
  intro u v huv
  apply (WithLp.ext_iff 2).mpr
  funext p
  cases p with
  | none => exact (scalarTransport N L).injective (congrArg Prod.fst huv)
  | some p => exact (scalarTransport N L).injective (congrArg (fun w => w.2 p) huv)

theorem TorusScalarInjectiveStatement_holds :
    SFLean.Full.Operators.TorusScalarInjectiveStatement := by
  intro N L a u hu v hv hs
  apply donorJet_injective N L
  exact OAI.HardSphere.dirichlet_scalar_injective
    (donorJet_mem_dirichlet hu) (donorJet_mem_dirichlet hv)
    (congrArg (scalarTransport N L) hs)

end SFLean.Full.Operators.Fix.Reuse.OPW007
