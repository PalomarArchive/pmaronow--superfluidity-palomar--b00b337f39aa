module

public import SFLean.W.MGX103.Pairing
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX103
open SFLean.Full.Magnetic SFLean.Full.Defs

theorem circleLaw_eq (L : Length) :
    Operators.circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  simpa only [Operators.circleLaw, Operators.realLebesgue,
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add] using
      (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq (N : ℕ) (L : Length) :
    Operators.torusLaw N L =
      (MeasureSpace.volume : Measure (Operators.Configuration N L)) := by
  simp only [Operators.torusLaw, circleLaw_eq]
  rfl

theorem endpoint_preserving (p : Problem) (t : ℝ) (s : Paths.Time) :
    MeasurePreserving (fun x : Path p => x s) (freeLaw p t)
      (Operators.torusLaw p.N p.M) := by
  rw [torusLaw_eq]
  change MeasurePreserving (fun x : Path p => x s)
    (((coordinateWiener p.N).prod (Operators.torusLaw p.N p.M)).map
      (fun z => trajectory p t z.1 z.2)) _
  rw [torusLaw_eq]
  exact OAI.HardSphere.freePathLaw_marginal p.N p.M t s

theorem N8EndpointMarginalsStatement_holds :
    SFLean.Full.Magnetic.N8EndpointMarginalsStatement := by
  intro _ p t _ s
  exact endpoint_preserving p t s

theorem N8SupportStatement_holds : SFLean.Full.Magnetic.N8SupportStatement := by
  classical
  intro hc p hp t ht f
  let v := transition p t f
  have huLp := (Lp.memLp v).indicator hp.2.1.measurableSet.compl
  let u : Hilbert p := huLp.toLp (p.domainᶜ.indicator (fun X => v X))
  have hu : u =ᵐ[Operators.torusLaw p.N p.M]
      p.domainᶜ.indicator (fun X => v X) := huLp.coeFn_toLp
  have hz : inner ℂ u v = 0 := by
    rw [((hc p hp t ht).1 u f).2]
    apply integral_eq_zero_of_ae
    filter_upwards [(endpoint_preserving p t Paths.zeroTime).quasiMeasurePreserving.ae hu]
      with x hx
    by_cases hs : x ∈ survival p
    · have hxG : x Paths.zeroTime ∈ p.domain := hs Paths.zeroTime
      simp [pathPairing, hx, hxG]
    · simp [pathPairing, multiplier, Set.indicator_of_notMem hs]
  have huu : inner ℂ u u = inner ℂ u v := by
    simp only [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu] with X hX
    by_cases hG : X ∈ p.domain <;> simp [hX, hG]
  have hu0 : u = 0 := inner_self_eq_zero.mp (huu.trans hz)
  have hz' : u =ᵐ[Operators.torusLaw p.N p.M] (fun _ => (0 : ℂ)) := by
    rw [hu0]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hu, hz'] with X hX h0 hG
  simpa [hG] using hX.symm.trans h0

end SFLean.Full.W.MGX103
