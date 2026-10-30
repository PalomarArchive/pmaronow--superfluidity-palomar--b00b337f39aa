module

public import SFLean.W.WSFK.Coordinates
public import SFLean.W.PATH028.Haar
public import SFLean.W.OPW001.NamedLaw

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.WSFK
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

theorem sector_ambientLaw {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) :
    B.law = Operators.torusLaw N L := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have hp := measurePreserving_pi
    (fun _ : Fin N => euclideanLebesgue.restrict {x : R3 | ∀ c, x c ∈ Ico 0 L.val})
    (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => PATH028.circleLebesgue L))
    (fun _ => PATH028.project_preserving L)
  have hlaw := hgeometry.2.2.2.2.2.2.2.1
  rw [hlaw]
  change (Measure.pi (fun _ : Fin N => euclideanLebesgue.restrict
    {x : R3 | ∀ c, x c ∈ Ico 0 L.val})).map (fun a i => project L (a i)) = _
  rw [hp.map_eq]
  simp only [Operators.torusLaw, OPW001.circleLaw_eq]

theorem flatten_preserving {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) :
    MeasurePreserving (flatten N L) B.law (Contrib.BHYP.periodicLaw (Direction N) L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : IsFiniteMeasure (Operators.circleLaw L) := by
    rw [OPW001.circleLaw_eq]
    infer_instance
  refine ⟨measurable_flatten N L, ?_⟩
  rw [sector_ambientLaw B hgeometry]
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_flatten N L) (MeasurableSet.univ_pi hs)]
  have he : (flatten N L) ⁻¹' (univ.pi s) =
      univ.pi (fun i : Fin N => univ.pi (fun c : Fin 3 => s (i,c))) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    change (∀ p : Direction N, x p.1 p.2 ∈ s p) ↔ ∀ i c, x i c ∈ s (i,c)
    exact Prod.forall
  rw [he, Operators.torusLaw, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : Direction N => Operators.circleLaw L (s p))).symm

theorem sector_law_finite {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L)) : IsFiniteMeasure B.law := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [sector_ambientLaw B hgeometry, Operators.torusLaw]
  let : IsFiniteMeasure (Operators.circleLaw L) := by
    rw [OPW001.circleLaw_eq]
    infer_instance
  infer_instance

end SFLean.Full.W.WSFK
