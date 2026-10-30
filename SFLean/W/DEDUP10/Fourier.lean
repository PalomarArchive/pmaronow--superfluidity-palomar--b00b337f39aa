module

public import SFLean.Full.Contrib.DEDUP.Fourier
public import SFLean.W.ARM22.Fourier
public import SFLean.W.THW045.Sector
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.DEDUP10
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.ARM22

theorem cube_compact (c : Point) (l : ℝ) : IsCompact (cube c l) := by
  have he : cube c l = Set.univ.pi (fun q => Icc (c q) (c q + l)) := by
    ext y
    simp only [cube, mem_ofPred_eq, mem_univ_pi, mem_Icc]
  rw [he]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem cube_project_preserving (L : OAI.HardSphere.Length) (c : Point) :
    MeasurePreserving (fun y : Point => fun q => (y q : AddCircle L.val))
      (euclideanLaw.restrict (cube c L.val))
      (MeasureSpace.volume : Measure (OAI.HardSphere.Torus L)) := by
  rw [THW045.cube_restrict_eq_pi]
  apply measurePreserving_pi
  intro q
  rw [THW045.realLaw_eq_lebesgue]
  simpa only [restrict_Ioc_eq_restrict_Icc] using
    AddCircle.measurePreserving_mk L.val (c q)

theorem cube_synthesis_integral (l : ℝ) (hl : 0 < l) (c : Point)
    (s : Finset Point)
    (hs : ∀ k ∈ s, ∃ m : Fin 3 → ℤ, ∀ q, k q = 2*Real.pi*(m q : ℝ)/l)
    (z : Point → ℂ) :
    (∫ y, ‖∑ k ∈ s, z k * phase k y‖^2 ∂euclideanLaw.restrict (cube c l)) =
      l^3 * ∑ k ∈ s, ‖z k‖^2 := by
  classical
  let L : OAI.HardSphere.Length := ⟨l, hl⟩
  have hall : ∀ k : Point, ∃ m : Fin 3 → ℤ,
      ∀ q, k ∈ s → k q = 2*Real.pi*(m q : ℝ)/l := by
    intro k
    by_cases hk : k ∈ s
    · obtain ⟨m, hm⟩ := hs k hk
      exact ⟨m, fun q _ => hm q⟩
    · exact ⟨0, fun _ h => (hk h).elim⟩
  choose m hm using hall
  let F (y : OAI.HardSphere.Torus L) : ℂ :=
    ∑ k ∈ s, z k * ∏ q, fourier (m k q) (y q)
  have hF : Continuous (fun y => ‖F y‖^2) := by
    dsimp [F]
    fun_prop
  have hrep (y : Point) :
      F (fun q => (y q : AddCircle L.val)) = ∑ k ∈ s, z k * phase k y := by
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    have hk' : k = fun q => 2*Real.pi*(m k q : ℝ)/L.val :=
      funext fun q => hm k q hk
    exact (phase_eq_fourier L (m k) y).symm.trans
      (congrArg (fun t => phase t y) hk'.symm)
  have hc := integral_map (μ := euclideanLaw.restrict (cube c L.val))
    (cube_project_preserving L c).measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [(cube_project_preserving L c).map_eq] at hc
  have ht := integral_map (μ := pointLaw (.torus L))
    (point_project_preserving L).measurable.aemeasurable
    hF.aestronglyMeasurable
  rw [(point_project_preserving L).map_eq] at ht
  simp only [hrep] at hc ht
  exact hc.symm.trans (ht.trans (phase_synthesis_integral L s hs z))

theorem cube_synthesis_integrable (c : Point) (l : ℝ) (s : Finset Point)
    (z : Point → ℂ) :
    Integrable (fun y => ‖∑ k ∈ s, z k * phase k y‖^2)
      (euclideanLaw.restrict (cube c l)) := by
  let : IsLocallyFiniteMeasure euclideanLaw := by
    unfold euclideanLaw realLaw
    infer_instance
  have hcont : Continuous (fun y => ‖∑ k ∈ s, z k * phase k y‖^2) := by
    exact (continuous_finsetSum s (fun k _ =>
      continuous_const.mul (continuous_phase k))).norm.pow 2
  exact hcont.continuousOn.integrableOn_compact (cube_compact c l)

end SFLean.Full.W.DEDUP10
