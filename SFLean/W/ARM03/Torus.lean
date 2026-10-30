module

public import SFLean.W.ARM03.Hilbert
public import SFLean.W.OPW001.NamedLaw
public import SFLean.W.OPW002.ScalarTransport
public import SFLean.Full.Operators.Fix.Reuse.OPW011.InfiniteDimension
public import SFLean.W.THW018.CarrierBasic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARM03
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem measure_equiv_toLp {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) {f : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    SFLean.Full.W.OPW002.measureEqualityL2Equiv h (hf.toLp f) = hg.toLp f := by
  subst ν
  rfl

def operatorScalar (j : ℕ) (L : OAI.HardSphere.Length) :
    SFLean.Full.Operators.TorusL2 j L ≃ₗᵢ[ℂ] Scalar (.torus L) j :=
  (SFLean.Full.W.OPW002.measureEqualityL2Equiv
    (SFLean.Full.W.OPW001.OAINamedLawStatement_holds j L)).trans
      (SFLean.Full.W.THW003.scalarTransport j L).symm

def operatorJet (j : ℕ) (L : OAI.HardSphere.Length) :
    SFLean.Full.Operators.TorusJet j L ≃ₗᵢ[ℂ] HilbertJet (.torus L) j :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => operatorScalar j L

theorem project_operator_preserving (j : ℕ) (L : OAI.HardSphere.Length) :
    MeasurePreserving (OAI.HardSphere.project j L)
      (configLaw (.torus L) j) (SFLean.Full.Operators.torusLaw j L) := by
  rw [SFLean.Full.W.OPW001.OAINamedLawStatement_holds j L]
  exact SFLean.Full.W.THW003.project_preserving j L

theorem operatorScalar_toLp {j : ℕ} {L : OAI.HardSphere.Length}
    {f : OAI.HardSphere.Configuration j L → ℂ}
    (hf : MemLp f 2 (SFLean.Full.Operators.torusLaw j L))
    (hg : MemLp (f ∘ OAI.HardSphere.project j L) 2 (configLaw (.torus L) j)) :
    operatorScalar j L (hf.toLp f) = hg.toLp (f ∘ OAI.HardSphere.project j L) := by
  have hν : MemLp f 2 (SFLean.Full.W.THW003.quotientLaw j L) := by
    change MemLp f 2 (MeasureSpace.volume : Measure (OAI.HardSphere.Configuration j L))
    rw [← SFLean.Full.W.OPW001.OAINamedLawStatement_holds j L]
    exact hf
  apply (SFLean.Full.W.THW003.scalarTransport j L).injective
  change (SFLean.Full.W.THW003.scalarTransport j L)
    ((SFLean.Full.W.THW003.scalarTransport j L).symm
      (SFLean.Full.W.OPW002.measureEqualityL2Equiv
        (SFLean.Full.W.OPW001.OAINamedLawStatement_holds j L) (hf.toLp f))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (measure_equiv_toLp
    (SFLean.Full.W.OPW001.OAINamedLawStatement_holds j L) hf hν).trans
      (SFLean.Full.W.THW003.scalarTransport_toLp_eq hg hν (fun _ => rfl)).symm

theorem operator_core (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    {u : SFLean.Full.Operators.TorusJet j L}
    (hu : u ∈ SFLean.Full.Operators.torusSmoothJets j L r) :
    jetEquiv (.torus L) j (operatorJet j L u) ∈ smoothCore (.torus L) r j univ true := by
  rcases hu with ⟨f, hs, _, hsupport, hsym, hf, hd, rfl⟩
  let F : Config j → ℂ := f ∘ OAI.HardSphere.project j L
  have hp : periodic (.torus L) j F := by
    intro z X
    change f (OAI.HardSphere.project j L (fun i c => X i c + L.val * (z i c : ℝ))) = _
    rw [SFLean.Full.W.THW003.project_period]
    rfl
  have hder (p : Direction j) : derivative j F p =
      SFLean.Full.Operators.torusDerivative j L f p ∘ OAI.HardSphere.project j L := by
    funext X
    exact (OAI.HardSphere.coordDerivative_project f p X).symm
  have hF := hf.comp_measurePreserving (project_operator_preserving j L)
  have hD (p : Direction j) : MemLp (derivative j F p) 2 (configLaw (.torus L) j) := by
    rw [hder]
    exact (hd p).comp_measurePreserving (project_operator_preserving j L)
  refine ⟨F, hs, hp, trivial, ?_, ?_, hF, hD, ?_⟩
  · intro X hX
    have hX' := hsupport (tsupport_comp_subset_preimage f
      (OAI.HardSphere.continuous_project j L) hX)
    refine ⟨by simp [physicalRegion], ?_⟩
    exact hX'
  · intro _ π X
    exact hsym π (OAI.HardSphere.project j L X)
  · apply Prod.ext
    · exact operatorScalar_toLp hf hF
    · funext p
      change operatorScalar j L ((hd p).toLp _) = (hD p).toLp _
      exact (operatorScalar_toLp (hd p)
        ((hd p).comp_measurePreserving (project_operator_preserving j L))).trans
          (MemLp.toLp_congr _ _ (Eventually.of_forall fun X => (congrFun (hder p) X).symm))

theorem operator_domain (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ)
    {u : SFLean.Full.Operators.TorusJet j L}
    (hu : u ∈ SFLean.Full.Operators.torusFormDomain j L r) :
    operatorJet j L u ∈ hilbertForm (.torus L) r j := by
  change jetEquiv (.torus L) j (operatorJet j L u) ∈ closure _
  apply map_mem_closure ((jetEquiv (.torus L) j).continuous.comp
    (operatorJet j L).continuous) hu
  exact fun v hv => operator_core j L r hv

theorem sector_allowed_nonempty (L : OAI.HardSphere.Length)
    (hg : geometryValid (.torus L)) (r : ℝ) (j : ℕ)
    (hn : nonzeroSector (.torus L) r j) :
    (SFLean.Full.Operators.torusAllowed j L r).Nonempty := by
  obtain ⟨u, hu, hnorm⟩ := hn
  have hs := (SFLean.Full.W.THW018.scalarCarrier_subset_physicalScalar
    (.torus L) hg r j true (subset_closure ⟨u, hu, rfl⟩)).1
  by_contra h
  have hz : u.1 = 0 := by
    apply Lp.ext
    filter_upwards [hs, Lp.coeFn_zero ℂ 2 (configLaw (.torus L) j)] with X hX h0
    rw [h0]
    apply hX
    intro hallowed
    apply h
    exact ⟨OAI.HardSphere.project j L X, hallowed.2⟩
  simp [hz] at hnorm

theorem torus_infinite (L : OAI.HardSphere.Length)
    (hg : geometryValid (.torus L)) (r : ℝ) (hr : 0 < r)
    (j : ℕ) (hj : 0 < j) (hn : nonzeroSector (.torus L) r j) :
    SFLean.Full.Operators.InfiniteFormDimensionStatement
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)) := by
  have hinf := SFLean.Full.Operators.Fix.Reuse.OPW011.TorusInfiniteDimensionStatement_holds
    j hj L r hr (sector_allowed_nonempty L hg r j hn)
  intro k
  obtain ⟨E, hE, hdim, hsub, _⟩ := hinf k
  let := hE
  let J := (operatorJet j L).toLinearEquiv
  have hinc : (E.map J.toLinearMap : Set (HilbertJet (.torus L) j)) ⊆
      (hilbertForm (.torus L) r j : Set (HilbertJet (.torus L) j)) := by
    rintro _ ⟨u, hu, rfl⟩
    exact operator_domain j L r (hsub hu)
  refine ⟨E.map J.toLinearMap, ?_, ?_, ?_, ?_⟩
  · exact (J.submoduleMap E).finiteDimensional
  · rw [J.finrank_map_eq, hdim]
  · exact hinc
  · intro u hu v hv he
    apply (jetEquiv (.torus L) j).injective
    exact SFLean.Full.W.THX001.form_scalar_injOn (.torus L) r j univ true
      (hinc hu) (hinc hv) he

end SFLean.Full.W.ARM03
