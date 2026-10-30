module

public import SFLean.Full.Magnetic.OpenSetNodes
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Topology

namespace SFLean.Full.W.MGX077
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem coordinates_preserving :
    MeasurePreserving (WithLp.ofLp : Paths.R3 → (Fin 3 → ℝ))
      Paths.euclideanLebesgue (Measure.pi fun _ : Fin 3 => Operators.realLebesgue) := by
  simpa only [Paths.euclideanLebesgue, Operators.realLebesgue,
    OrthonormalBasis.addHaar_eq_volume, ← volume_pi]
    using (PiLp.volume_preserving_ofLp (Fin 3))

theorem realLebesgue_sigmaFinite : SigmaFinite Operators.realLebesgue := by
  unfold Operators.realLebesgue
  infer_instance

theorem circleLaw_finite (M : Length) : IsFiniteMeasure (Operators.circleLaw M) := by
  unfold Operators.circleLaw Operators.realLebesgue
  rw [OrthonormalBasis.addHaar_eq_volume]
  infer_instance

theorem project_preserving (M : Length) :
    MeasurePreserving (Paths.project M)
      (Paths.euclideanLebesgue.restrict {Y | ∀ c, Y c ∈ Ico 0 M.val})
      (Measure.pi fun _ : Fin 3 => Operators.circleLaw M) := by
  have := realLebesgue_sigmaFinite
  have := circleLaw_finite M
  have hr := coordinates_preserving.restrict_preimage
    (MeasurableSet.univ_pi fun _ : Fin 3 => measurableSet_Ico (a := (0 : ℝ)) (b := M.val))
  rw [Measure.restrict_pi_pi] at hr
  have he : (WithLp.ofLp : Paths.R3 → (Fin 3 → ℝ)) ⁻¹'
      (univ.pi fun _ => Ico 0 M.val) = {Y | ∀ c, Y c ∈ Ico 0 M.val} := by
    ext Y
    simp
  rw [he] at hr
  have hq : MeasurePreserving (fun t : ℝ => (t : AddCircle M.val))
      (Operators.realLebesgue.restrict (Ico 0 M.val)) (Operators.circleLaw M) :=
    ⟨by fun_prop, rfl⟩
  exact (measurePreserving_pi _ _ (fun _ : Fin 3 => hq)).comp hr

theorem torusLebesgue_eq_torusLaw (N : ℕ) (M : Length) :
    Paths.torusLebesgue N M = Operators.torusLaw N M := by
  have : SigmaFinite Paths.euclideanLebesgue := by
    unfold Paths.euclideanLebesgue
    infer_instance
  have := circleLaw_finite M
  have he : Paths.fundamentalCube N M =
      univ.pi (fun _ : Fin N => {Y : Paths.R3 | ∀ c, Y c ∈ Ico 0 M.val}) := by
    ext X
    simp [Paths.fundamentalCube]
  unfold Paths.torusLebesgue Paths.startLaw
  rw [he, Paths.configurationLebesgue, Measure.restrict_pi_pi]
  exact (measurePreserving_pi _ _ (fun _ : Fin N => project_preserving M)).map_eq

theorem configuration_coordinates_preserving (N : ℕ) : MeasurePreserving
    (fun (X : Paths.Start N) (d : Paths.Direction N) => X d.1 d.2)
    (Paths.configurationLebesgue N)
    (Measure.pi fun _ : Paths.Direction N => Operators.realLebesgue) := by
  have := realLebesgue_sigmaFinite
  have : SigmaFinite Paths.euclideanLebesgue := by
    unfold Paths.euclideanLebesgue
    infer_instance
  refine ⟨by fun_prop, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
  have he : (fun (X : Paths.Start N) (d : Paths.Direction N) => X d.1 d.2) ⁻¹'
      univ.pi s = univ.pi (fun i : Fin N =>
        (WithLp.ofLp : Paths.R3 → (Fin 3 → ℝ)) ⁻¹' univ.pi (fun c => s (i, c))) := by
    ext X
    simp only [mem_preimage, mem_univ_pi]
    exact ⟨fun h i c => h (i, c), fun h d => h d.1 d.2⟩
  rw [he, Paths.configurationLebesgue, Measure.pi_pi, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Measure.map_apply coordinates_preserving.measurable
    (MeasurableSet.univ_pi fun c => hs (i, c)), coordinates_preserving.map_eq,
    Measure.pi_pi]

theorem startAmbient_preserving (N : ℕ) :
    MeasurePreserving (startAmbient : Paths.Start N → Operators.Ambient N)
      (Paths.configurationLebesgue N) (Operators.ambientLaw N) := by
  have ht : MeasurePreserving
      (WithLp.toLp 2 : (Paths.Direction N → ℝ) → Operators.Ambient N)
      (Measure.pi fun _ : Paths.Direction N => Operators.realLebesgue)
      (Operators.ambientLaw N) := by
    simpa only [Operators.ambientLaw, Operators.realLebesgue,
      OrthonormalBasis.addHaar_eq_volume, ← volume_pi]
      using (PiLp.volume_preserving_toLp (Paths.Direction N))
  exact ht.comp (configuration_coordinates_preserving N)

theorem R02NamedLawsStatement_holds : SFLean.Full.Magnetic.R02NamedLawsStatement := by
  exact ⟨torusLebesgue_eq_torusLaw, fun N => (startAmbient_preserving N).map_eq⟩

end SFLean.Full.W.MGX077
