module

public import SFLean.W.F2MAG001.Derivatives
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG001
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem ambientShift_injective (N : ℕ) (offset : R3) :
    Function.Injective (ambientShift (N := N) offset) :=
  Function.LeftInverse.injective (ambientShift_neg_cancel offset)

theorem shift_smooth {N : ℕ} {f : Operators.Ambient N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (offset : R3) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ ambientShift offset) :=
  hf.comp (contDiff_id.add contDiff_const)

theorem shift_compact {N : ℕ} {f : Operators.Ambient N → ℂ}
    (hf : HasCompactSupport f) (offset : R3) : HasCompactSupport (f ∘ ambientShift offset) :=
  hf.comp_homeomorph (Homeomorph.addRight (startAmbient (fun _ : Fin N => offset)))

theorem shift_derivative {N : ℕ} (f : Operators.Ambient N → ℂ) (offset : R3)
    (d : Operators.Direction N) (X : Operators.Ambient N) :
    Operators.ambientDerivative N (f ∘ ambientShift offset) d X =
      Operators.ambientDerivative N f d (ambientShift offset X) := by
  unfold Operators.ambientDerivative
  change fderiv ℝ (fun Y => f (Y + startAmbient (fun _ : Fin N => offset))) X _ = _
  rw [fderiv_comp_add_right]
  rfl

theorem shift_symmetric {N : ℕ} {f : Operators.Ambient N → ℂ}
    (hf : ∀ (σ : Equiv.Perm (Fin N)) X, f (Operators.ambientPermute σ X) = f X)
    (offset : R3) :
    ∀ (σ : Equiv.Perm (Fin N)) X,
      (f ∘ ambientShift offset) (Operators.ambientPermute σ X) = (f ∘ ambientShift offset) X := by
  intro σ X
  exact hf σ (ambientShift offset X)

theorem shift_supported_forward (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    {f : Operators.Ambient g.N → ℂ}
    (hs : tsupport f ⊆ Operators.containerAllowed g.N (container g) g.exclusion) :
    tsupport (f ∘ ambientShift (-offset)) ⊆
      euclideanDomain (embeddedProblem g M offset center field mode b R) := by
  intro X hX
  have hmem := hs (tsupport_comp_subset_preimage f
    (show Continuous (ambientShift (N := g.N) (-offset)) from
      continuous_id.add continuous_const) hX)
  rw [euclideanDomain_eq_shift g M offset center field mode b R he]
  exact ⟨ambientShift (-offset) X, hmem, ambientShift_cancel_neg offset X⟩

theorem shift_supported_reverse (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    {f : Operators.Ambient g.N → ℂ}
    (hs : tsupport f ⊆ euclideanDomain (embeddedProblem g M offset center field mode b R)) :
    tsupport (f ∘ ambientShift offset) ⊆
      Operators.containerAllowed g.N (container g) g.exclusion := by
  intro X hX
  have hmem := hs (tsupport_comp_subset_preimage f
    (show Continuous (ambientShift (N := g.N) offset) from
      continuous_id.add continuous_const) hX)
  rw [euclideanDomain_eq_shift g M offset center field mode b R he] at hmem
  obtain ⟨Y, hY, heq⟩ := hmem
  exact (ambientShift_injective g.N offset heq) ▸ hY

theorem ambient_memLp {N : ℕ} {f : Operators.Ambient N → ℂ}
    (hf : Continuous f) (hc : HasCompactSupport f) : MemLp f 2 (Operators.ambientLaw N) := by
  rw [Operators.ambientLaw, OrthonormalBasis.addHaar_eq_volume]
  exact hf.memLp_of_hasCompactSupport hc

theorem ambient_derivative_memLp {N : ℕ} {f : Operators.Ambient N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (d : Operators.Direction N) :
    MemLp (Operators.ambientDerivative N f d) 2 (Operators.ambientLaw N) :=
  ambient_memLp ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hc.fderiv_apply ℝ _)

theorem torus_memLp {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift N => f (Operators.project N M Y))) :
    MemLp f 2 (Operators.torusLaw N M) := by
  rw [SFLean.Full.W.OPW011.torusLaw_eq]
  exact (OAI.HardSphere.continuous_of_continuous_lift hf.continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace f)

theorem torus_derivative_memLp {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift N => f (Operators.project N M Y)))
    (d : Operators.Direction N) : MemLp (Operators.torusDerivative N M f d) 2
      (Operators.torusLaw N M) := by
  rw [SFLean.Full.W.OPW011.torusLaw_eq]
  exact (OAI.HardSphere.continuous_coordDerivative hf d).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem toL2_eq_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : MemLp f 2 μ) : toL2 μ f = hf.toLp f := dite_eq_left hf

theorem testJet_eq {p : Problem} {f : State p → ℂ} (hf : MemLp f 2 (Operators.torusLaw p.N p.M))
    (hd : ∀ d, MemLp (Operators.torusDerivative p.N p.M f d) 2 (Operators.torusLaw p.N p.M)) :
    testJet p f = Operators.makeJet (hf.toLp f)
      (fun d => (hd d).toLp (Operators.torusDerivative p.N p.M f d)) := by
  unfold testJet
  simp_rw [toL2_eq_toLp hf, toL2_eq_toLp (hd _)]

end SFLean.Full.W.F2MAG001
