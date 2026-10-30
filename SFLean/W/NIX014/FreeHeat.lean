module

public import SFLean.W.NIX014.Fourier
public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW043.MinmaxComparison
public import SFLean.W.OPW033.Enumeration
public import SFLean.W.OPW036.TorusHeatMajorant

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX014

open SFLean.Full.Operators SFLean.Full.Normal
open SFLean.Full.Operators.Fix.Reuse.OPW007

theorem distinguishedSmooth_donor_mem {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedSmoothJets n L a) :
    donorJet u ∈ Set.range (OAI.HardSphere.SmoothTest.jet
      (N := n + 1) (L := L) (a := a)) := by
  rcases hu with ⟨f, hf, hc, hs, _, h0, hg, rfl⟩
  have h0' : MemLp f 2 (MeasureSpace.volume : Measure (Configuration (n + 1) L)) := by
    simpa only [torusLaw_eq_donor] using h0
  have hg' : ∀ p, MemLp (OAI.HardSphere.coordDerivative (n + 1) L f p) 2
      (MeasureSpace.volume : Measure (Configuration (n + 1) L)) := by
    intro p
    change MemLp (torusDerivative (n + 1) L f p) 2 _
    rw [← torusLaw_eq_donor (n + 1) L]
    exact hg p
  let g : OAI.HardSphere.SmoothTest (n + 1) L a :=
    { toFun := f
      smooth := hf
      compact := hc
      support_allowed := fun X hX i j hij => hs hX i j (ne_of_lt hij)
      memLp := h0'
      partial_memLp := hg' }
  refine ⟨g, ?_⟩
  apply Prod.ext
  · exact (l2MeasureEquiv_toLp (torusLaw_eq_donor (n + 1) L) h0 h0').symm
  · funext p
    exact (l2MeasureEquiv_toLp (torusLaw_eq_donor (n + 1) L) (hg p) (hg' p)).symm

theorem distinguished_donor_mem {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet (n + 1) L} (hu : u ∈ distinguishedDomain n L a) :
    donorJet u ∈ OAI.HardSphere.dirichletDomain (n + 1) L a := by
  exact map_mem_closure (continuous_donorJet (n + 1) L) hu
    (fun _ h => distinguishedSmooth_donor_mem h)

theorem distinguished_scalar_injective (n : ℕ) (L : Length) (a : ℝ) :
    Set.InjOn scalar (distinguishedDomain n L a) := by
  intro u hu v hv hs
  apply donorJet_injective (n + 1) L
  exact OAI.HardSphere.dirichlet_scalar_injective
    (distinguished_donor_mem hu) (distinguished_donor_mem hv)
    (congrArg (scalarTransport (n + 1) L) hs)

theorem distinguished_free_level (n : ℕ) (L : Length) (a : ℝ)
    (e : ℕ ≃ (Direction (n + 1) → ℤ))
    (he : Monotone (fun j => freeTorusEnergy (n + 1) L (e j))) (k : ℕ) :
    (freeTorusEnergy (n + 1) L (e k) : EReal) ≤
      minmax scalar (distinguishedDomain n L a) kinetic k := by
  classical
  let s : TorusJet (n + 1) L →ₗ[ℂ] TorusL2 (n + 1) L :=
    (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction (n + 1)) => TorusL2 (n + 1) L)
      none).toLinearMap
  let F : TorusJet (n + 1) L →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun j =>
    (innerSL ℂ (fourierBasis (n + 1) L (e j.val))).toLinearMap.comp
      ((scalarTransport (n + 1) L).toLinearMap.comp s)
  apply SFLean.Full.Operators.Fix.Reuse.OPW043.minmax_ge_of_finite_coordinates
    s (distinguishedDomain n L a) kinetic k (freeTorusEnergy (n + 1) L (e k)) F
    (distinguished_scalar_injective n L a)
  intro u hu hz
  have hz' : ∀ j : Fin k,
      inner ℂ (fourierBasis (n + 1) L (e j.val)) (donorJet u).1 = 0 := by
    intro j
    exact congrFun hz j
  have ht := fourier_tail_lower (distinguished_donor_mem hu) e he k hz'
  change freeTorusEnergy (n + 1) L (e k) * ‖scalar u‖ ^ 2 ≤ kinetic u
  simpa only [donorJet, LinearIsometryEquiv.norm_map, kinetic] using ht

theorem DistinguishedFreeHeatStatement_holds :
    SFLean.Full.Normal.DistinguishedFreeHeatStatement := by
  intro n L a β hβ
  obtain ⟨e, he⟩ := SFLean.Full.W.OPW033.FreeTorusEnumerationStatement_holds
    (n + 1) (Nat.succ_pos n) L
  calc
    distinguishedHeat n L a β ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-β * freeTorusEnergy (n + 1) L (e k))) := by
      apply ENNReal.tsum_le_tsum
      intro k
      exact SFLean.Full.W.OPW036.heatWeight_le_of_coe_le hβ.le
        (distinguished_free_level n L a e he k)
    _ = freeTorusHeat (n + 1) L β := e.tsum_eq
      (fun w => ENNReal.ofReal (Real.exp (-β * freeTorusEnergy (n + 1) L w)))

end SFLean.Full.W.NIX014
