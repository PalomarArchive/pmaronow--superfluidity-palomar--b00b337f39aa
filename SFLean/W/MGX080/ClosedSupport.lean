module

public import SFLean.Full.Magnetic.OpenSetNodes
public import SFLean.W.OPW009.Measure
public import OAI.Analysis.HardSphere.FormDomain.DirichletScalarInjective
public import OAI.Analysis.HardSphere.Fourier.CharacterDerivativeFactor

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX080
open SFLean.Full.Magnetic SFLean.Full.Defs

def namedSmoothJets (N : ℕ) (L : Length)
    (μ : Measure (Operators.Configuration N L)) (G : Set (Operators.Configuration N L)) :
    Set (Operators.FormJet (Lp ℂ 2 μ) (Operators.Direction N)) :=
  {u | ∃ f : Operators.Configuration N L → ℂ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift N => f (Operators.project N L Y)) ∧
    HasCompactSupport f ∧ tsupport f ⊆ G ∧
    ∃ hf : MemLp f 2 μ,
    ∃ hg : ∀ d, MemLp (Operators.torusDerivative N L f d) 2 μ,
      u = Operators.makeJet (hf.toLp f)
        (fun d => (hg d).toLp (Operators.torusDerivative N L f d))}

def toDonor (N : ℕ) (L : Length)
    (u : Operators.FormJet (OAI.HardSphere.ScalarL2 N L) (Operators.Direction N)) :
    OAI.HardSphere.Jet N L := (Operators.scalar u, Operators.gradient u)

def fromDonor (N : ℕ) (L : Length) (u : OAI.HardSphere.Jet N L) :
    Operators.FormJet (OAI.HardSphere.ScalarL2 N L) (Operators.Direction N) :=
  Operators.makeJet u.1 u.2

theorem continuous_toDonor (N : ℕ) (L : Length) : Continuous (toDonor N L) := by
  exact ((PiLp.continuous_apply 2 _ none).prodMk
    (continuous_pi fun d => PiLp.continuous_apply 2 _ (some d)))

theorem continuous_fromDonor (N : ℕ) (L : Length) : Continuous (fromDonor N L) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro d
  cases d with
  | none => exact continuous_fst
  | some d => exact (continuous_apply d).comp continuous_snd

theorem fromDonor_toDonor (N : ℕ) (L : Length)
    (u : Operators.FormJet (OAI.HardSphere.ScalarL2 N L) (Operators.Direction N)) :
    fromDonor N L (toDonor N L u) = u := by
  apply (WithLp.ext_iff 2).mpr
  funext d
  cases d <;> rfl

theorem closedSupport_named (N : ℕ) (L : Length)
    (μ : Measure (Operators.Configuration N L))
    (hμ : μ = (MeasureSpace.volume : Measure (Operators.Configuration N L)))
    (G C : Set (Operators.Configuration N L))
    (hG : IsOpen G) (hC : IsClosed C) (hCG : C ⊆ G)
    (u : Operators.FormJet (Lp ℂ 2 μ) (Operators.Direction N))
    (hu : u ∈ closure (namedSmoothJets N L μ univ))
    (hz : Supported μ C (Operators.scalar u)) :
    u ∈ closure (namedSmoothJets N L μ G) := by
  subst μ
  let w := toDonor N L u
  have hw : w ∈ OAI.HardSphere.dirichletDomain N L (-1) := by
    apply map_mem_closure (continuous_toDonor N L) hu
    rintro v ⟨f, hs, hcomp, -, hf, hg, rfl⟩
    let g : OAI.HardSphere.SmoothTest N L (-1) := {
      toFun := f
      smooth := hs
      compact := hcomp
      support_allowed := by
        rw [OAI.HardSphere.allowed_of_neg N L (by norm_num : (-1 : ℝ) < 0)]
        exact subset_univ _
      memLp := hf
      partial_memLp := hg }
    exact ⟨g, rfl⟩
  obtain ⟨m, hm1, hmsupp⟩ := OAI.HardSphere.exists_smooth_cutoff N L hC hG hCG
  have he : (m.onJet w).1 = w.1 := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm m.toFun m.memLp_top w.1, hz]
      with X hc hzero
    change (m.onScalar w.1) X = w.1 X
    rw [OAI.HardSphere.SmoothMultiplier.onScalar, hc]
    by_cases h : X ∈ C
    · rw [hm1 h, Pi.one_apply, one_mul]
    · change m.toFun X * Operators.scalar u X = Operators.scalar u X
      rw [hzero h, mul_zero]
  have heq := OAI.HardSphere.dirichlet_scalar_injective (m.onJet_mem_domain hw) hw he
  have hv : fromDonor N L (m.onJet w) ∈ closure
      (namedSmoothJets N L (MeasureSpace.volume : Measure (Operators.Configuration N L)) G) := by
    apply map_mem_closure ((continuous_fromDonor N L).comp m.onJet.continuous) hw
    rintro v ⟨g, rfl⟩
    let h := g.multiply m
    refine ⟨h.toFun, h.smooth, h.compact, ?_, h.memLp, h.partial_memLp, ?_⟩
    · exact tsupport_mul_subset_left.trans hmsupp
    · change fromDonor N L (m.onJet g.jet) = fromDonor N L h.jet
      rw [← g.jet_multiply m]
  rw [heq] at hv
  exact (fromDonor_toDonor N L u) ▸ hv

theorem R07ClosedSupportStatement_holds : R07ClosedSupportStatement := by
  intro p hp C hC hCG u hu hz
  change u ∈ closure (namedSmoothJets p.N p.M (Operators.torusLaw p.N p.M) p.domain)
  exact closedSupport_named p.N p.M (Operators.torusLaw p.N p.M)
    (SFLean.Full.W.OPW009.torusLaw_eq p.N p.M) p.domain C hp.2.1 hC hCG u hu hz

end SFLean.Full.W.MGX080
