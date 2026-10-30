module

public import SFLean.Full.Magnetic.OpenSetNodes
public import OAI.Analysis.HardSphere.FormDomain.DirichletScalarInjective
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Topology.Algebra.Support

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX081
open SFLean.Full.Magnetic SFLean.Full.Operators

lemma derivative_zero (p : Problem) (d : Direction p.N) :
    torusDerivative p.N p.M 0 d = 0 := by
  funext X
  simp [torusDerivative]

lemma derivative_add {p : Problem} {f g : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y)))
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => g (project p.N p.M Y))) (d : Direction p.N) :
    torusDerivative p.N p.M (f + g) d =
      torusDerivative p.N p.M f d + torusDerivative p.N p.M g d := by
  funext X
  simp only [torusDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

lemma derivative_smul {p : Problem} {f : State p → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Lift p.N => f (project p.N p.M Y))) (c : ℂ) (d : Direction p.N) :
    torusDerivative p.N p.M (c • f) d = c • torusDerivative p.N p.M f d := by
  funext X
  simp only [torusDerivative, Pi.smul_apply]
  rw [fderiv_fun_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

lemma zero_mem_smoothJets (p : Problem) : (0 : Jet p) ∈ smoothJets p := by
  have hg : ∀ d, MemLp (torusDerivative p.N p.M 0 d) 2 (torusLaw p.N p.M) := by
    intro d
    rw [derivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, MemLp.zero, hg, ?_⟩
  simp only [derivative_zero, MemLp.toLp_zero]
  apply PiLp.ext
  intro d
  cases d <;> rfl

lemma add_mem_smoothJets {p : Problem} {u v : Jet p}
    (hu : u ∈ smoothJets p) (hv : v ∈ smoothJets p) : u + v ∈ smoothJets p := by
  rcases hu with ⟨f, hfs, hfc, hfa, hf, hfg, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hga, hg, hgg, rfl⟩
  have hgrad : ∀ d, MemLp (torusDerivative p.N p.M (f + g) d) 2 (torusLaw p.N p.M) := by
    intro d
    rw [derivative_add hfs hgs]
    exact (hfg d).add (hgg d)
  refine ⟨f + g, hfs.add hgs, hfc.add hgc,
    (tsupport_add _ _).trans (union_subset hfa hga), hf.add hg, hgrad, ?_⟩
  apply PiLp.ext
  intro d
  cases d with
  | none => rfl
  | some d =>
    change (hfg d).toLp _ + (hgg d).toLp _ = (hgrad d).toLp _
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (congrFun (derivative_add hfs hgs d).symm)

lemma smul_mem_smoothJets {p : Problem} {u : Jet p}
    (c : ℂ) (hu : u ∈ smoothJets p) : c • u ∈ smoothJets p := by
  rcases hu with ⟨f, hfs, hfc, hfa, hf, hfg, rfl⟩
  have hgrad : ∀ d, MemLp (torusDerivative p.N p.M (c • f) d) 2 (torusLaw p.N p.M) := by
    intro d
    rw [derivative_smul hfs]
    exact (hfg d).const_smul c
  refine ⟨c • f, hfs.const_smul c, hfc.smul_left,
    (tsupport_smul_subset_right (fun _ => c) f).trans hfa, hf.const_smul c, hgrad, ?_⟩
  apply PiLp.ext
  intro d
  cases d with
  | none => rfl
  | some d =>
    change c • (hfg d).toLp _ = (hgrad d).toLp _
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall (congrFun (derivative_smul hfs c d).symm)

def smoothSubmodule (p : Problem) : Submodule ℂ (Jet p) where
  carrier := smoothJets p
  zero_mem' := zero_mem_smoothJets p
  add_mem' := add_mem_smoothJets
  smul_mem' := fun c _ hu => smul_mem_smoothJets c hu

lemma formDomain_submodule (p : Problem) :
    ∃ Q : Submodule ℂ (Jet p), (Q : Set (Jet p)) = formDomain p :=
  ⟨(smoothSubmodule p).topologicalClosure, rfl⟩

lemma circleLaw_eq_donor (M : SFLean.Full.Operators.Length) :
    circleLaw M = (MeasureSpace.volume : Measure (AddCircle M.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle M.val))
    ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 M.val))) = _
  rw [restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk M.val 0).map_eq

lemma torusLaw_eq_donor (N : ℕ) (M : SFLean.Full.Operators.Length) :
    torusLaw N M = (MeasureSpace.volume : Measure (Configuration N M)) := by
  simp only [torusLaw, circleLaw_eq_donor]
  rfl

def l2MeasureEquiv {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) (h : μ = ν) : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 ν := by
  subst ν
  exact LinearIsometryEquiv.refl ℂ _

lemma l2MeasureEquiv_toLp {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) {f : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    l2MeasureEquiv μ ν h (hf.toLp f) = hg.toLp f := by
  subst ν
  rfl

def scalarTransport (p : Problem) :
    Hilbert p ≃ₗᵢ[ℂ] OAI.HardSphere.ScalarL2 p.N p.M :=
  l2MeasureEquiv _ _ (torusLaw_eq_donor p.N p.M)

def donorJet (p : Problem) (u : Jet p) : OAI.HardSphere.Jet p.N p.M :=
  (scalarTransport p (scalar u), fun d => scalarTransport p (gradient u d))

lemma continuous_donorJet (p : Problem) : Continuous (donorJet p) := by
  exact ((scalarTransport p).continuous.comp (PiLp.continuous_apply 2 _ none)).prodMk
    (continuous_pi fun d =>
      (scalarTransport p).continuous.comp (PiLp.continuous_apply 2 _ (some d)))

lemma donorJet_mem_smooth {p : Problem} {u : Jet p} (hu : u ∈ smoothJets p) :
    donorJet p u ∈ Set.range (OAI.HardSphere.SmoothTest.jet
      (N := p.N) (L := p.M) (a := -1)) := by
  rcases hu with ⟨f, hf, hc, _hs, h0, hg, rfl⟩
  have h0' : MemLp f 2 (MeasureSpace.volume : Measure (State p)) := by
    simpa only [torusLaw_eq_donor] using h0
  have hg' : ∀ d, MemLp (OAI.HardSphere.coordDerivative p.N p.M f d) 2
      (MeasureSpace.volume : Measure (State p)) := by
    intro d
    change MemLp (torusDerivative p.N p.M f d) 2 (MeasureSpace.volume : Measure (State p))
    rw [← torusLaw_eq_donor p.N p.M]
    exact hg d
  let g : OAI.HardSphere.SmoothTest p.N p.M (-1) :=
    { toFun := f
      smooth := hf
      compact := hc
      support_allowed := fun X _ i j _ =>
        lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)
      memLp := h0'
      partial_memLp := hg' }
  refine ⟨g, ?_⟩
  apply Prod.ext
  · exact (l2MeasureEquiv_toLp (torusLaw_eq_donor p.N p.M) h0 h0').symm
  · funext d
    exact (l2MeasureEquiv_toLp (torusLaw_eq_donor p.N p.M) (hg d) (hg' d)).symm

lemma donorJet_mem_dirichlet {p : Problem} {u : Jet p} (hu : u ∈ formDomain p) :
    donorJet p u ∈ OAI.HardSphere.dirichletDomain p.N p.M (-1) :=
  map_mem_closure (continuous_donorJet p) hu fun _ h => donorJet_mem_smooth h

lemma donorJet_injective (p : Problem) : Function.Injective (donorJet p) := by
  intro u v huv
  apply (WithLp.ext_iff 2).mpr
  funext d
  cases d with
  | none => exact (scalarTransport p).injective (congrArg Prod.fst huv)
  | some d => exact (scalarTransport p).injective (congrArg (fun w => w.2 d) huv)

lemma scalar_injective (p : Problem) : Set.InjOn scalar (formDomain p) := by
  intro u hu v hv he
  apply donorJet_injective p
  exact OAI.HardSphere.dirichlet_scalar_injective
    (donorJet_mem_dirichlet hu) (donorJet_mem_dirichlet hv)
    (congrArg (scalarTransport p) he)

theorem R09LinearGraphStatement_holds : SFLean.Full.Magnetic.R09LinearGraphStatement := by
  intro p _hp
  exact ⟨formDomain_submodule p, scalar_injective p⟩

end SFLean.Full.W.MGX081
