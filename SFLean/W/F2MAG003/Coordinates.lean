module

public import SFLean.Full.Fix2.MAG.NamedLaws
public import SFLean.W.PATH028.Haar
public import SFLean.W.OPW001.NamedLaw

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.W.F2MAG003
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem torus_named_law (N : ℕ) (M : Length) :
    Paths.torusLebesgue N M = Operators.torusLaw N M := by
  let : Fact (0 < M.val) := ⟨M.property⟩
  rw [SFLean.Full.W.PATH028.torusLebesgue_eq_pi]
  simp only [Operators.torusLaw, SFLean.Full.W.OPW001.circleLaw_eq,
    SFLean.Full.W.PATH028.circleLebesgue]

theorem startAmbient_preserving (N : ℕ) :
    MeasurePreserving (startAmbient (N := N))
      (Paths.configurationLebesgue N) (Operators.ambientLaw N) := by
  let μ : Measure ℝ := (stdOrthonormalBasis ℝ ℝ).toBasis.addHaar
  have he : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) Paths.euclideanLebesgue
      (Measure.pi (fun _ : Fin 3 => μ)) := by
    simpa only [Paths.euclideanLebesgue, μ, OrthonormalBasis.addHaar_eq_volume,
      volume_pi] using PiLp.volume_preserving_ofLp (Fin 3)
  have hp := measurePreserving_pi (fun _ : Fin N => Paths.euclideanLebesgue)
    (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => μ)) (fun _ => he)
  have hu : MeasurePreserving (fun X : Fin N → Fin 3 → ℝ => fun d : Paths.Direction N => X d.1 d.2)
      (Measure.pi (fun _ : Fin N => Measure.pi (fun _ : Fin 3 => μ)))
      (Measure.pi (fun _ : Paths.Direction N => μ)) := by
    constructor
    · fun_prop
    · apply Eq.symm
      apply Measure.pi_eq
      intro s hs
      rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
      have hpre : (fun X : Fin N → Fin 3 → ℝ => fun d : Paths.Direction N => X d.1 d.2) ⁻¹'
          univ.pi s = univ.pi (fun i => univ.pi (fun c => s (i,c))) := by
        ext X
        simp only [mem_preimage, mem_univ_pi, Prod.forall]
      rw [hpre, Measure.pi_pi]
      simp_rw [Measure.pi_pi]
      exact (Fintype.prod_prod_type (fun d : Paths.Direction N => μ (s d))).symm
  have ht : MeasurePreserving (@WithLp.toLp 2 (Paths.Direction N → ℝ))
      (Measure.pi (fun _ : Paths.Direction N => μ)) (Operators.ambientLaw N) := by
    simpa only [Operators.ambientLaw, μ, OrthonormalBasis.addHaar_eq_volume,
      volume_pi] using PiLp.volume_preserving_toLp (Paths.Direction N)
  exact ht.comp (hu.comp hp)

theorem named_laws : R02NamedLawsStatement :=
  ⟨torus_named_law, fun N => (startAmbient_preserving N).map_eq⟩

def startAmbientEquiv (N : ℕ) : Paths.Start N ≃ᵐ Operators.Ambient N where
  toFun := startAmbient
  invFun := ambientStart
  left_inv X := by
    funext i
    apply PiLp.ext
    intro c
    rfl
  right_inv X := by
    apply PiLp.ext
    intro d
    rfl
  measurable_toFun := (startAmbient_preserving N).measurable
  measurable_invFun := by
    change Measurable (ambientStart (N := N))
    unfold ambientStart Operators.position
    fun_prop

theorem startAmbient_allowed (g : Gas) (X : Paths.Start g.N) :
    startAmbient X ∈ Operators.containerAllowed g.N (container g) g.exclusion ↔
      X ∈ Paths.containerAllowed g.N g.L g.exclusion g.shape := by
  simp only [Operators.containerAllowed, Paths.containerAllowed, mem_setOf_eq, dist_eq_norm]
  rfl

end SFLean.Full.W.F2MAG003
