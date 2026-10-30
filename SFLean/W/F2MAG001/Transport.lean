module

public import SFLean.W.F2MAG001.Smooth

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG001
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

theorem container_toLp (hlaws : R02NamedLawsStatement)
    (g : Gas) (M : Length) (offset center field : R3) (mode : Bool) (b R : ℝ)
    (E : Operators.ContainerL2 g.N →L[ℂ] Operators.TorusL2 g.N M)
    (F : Operators.TorusL2 g.N M →L[ℂ] Operators.ContainerL2 g.N)
    (hEF : ContainerChartMaps g (embeddedProblem g M offset center field mode b R)
      offset rfl E F)
    {f : Operators.Ambient g.N → ℂ} (hf : MemLp f 2 (Operators.ambientLaw g.N))
    {q : Paths.Configuration g.N M → ℂ} (hq : MemLp q 2 (Operators.torusLaw g.N M))
    (hin : ∀ X ∈ translatedDomain g M offset,
      q X = f (ambientShift (-offset) (canonicalAmbient g.N M X)))
    (hout : ∀ X ∉ translatedDomain g M offset, q X = 0) :
    E (hf.toLp f) = hq.toLp q := by
  have hcoef := representative_ae hlaws g.N M
    (fun X => hf.toLp f (ambientShift (-offset) X) = f (ambientShift (-offset) X))
    ((ambientShift_preserving g.N (-offset)).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  apply Lp.ext
  filter_upwards [hEF.2.1 (hf.toLp f), hEF.2.2 (hf.toLp f), hcoef, hq.coeFn_toLp]
    with X hX hY hZ hqX
  rw [hqX]
  by_cases hdom : X ∈ translatedDomain g M offset
  · have h := hX hdom
    change E (hf.toLp f) X = hf.toLp f
      (startAmbient (fun i => Paths.representative g.N M X i - offset)) at h
    calc
      E (hf.toLp f) X = hf.toLp f
          (ambientShift (-offset) (canonicalAmbient g.N M X)) := by
        convert h using 1
        congr 1
      _ = f (ambientShift (-offset) (canonicalAmbient g.N M X)) := hZ
      _ = q X := (hin X hdom).symm
  · exact (hY hdom).trans (hout X hdom).symm

def forwardPhysical (g : Gas) (M : Length) (offset : R3) (f : Operators.Ambient g.N → ℂ) :
    Paths.Configuration g.N M → ℂ := forwardScalar g.N M (f ∘ ambientShift (-offset))

def reversePhysical (g : Gas) (M : Length) (offset : R3)
    (f : Paths.Configuration g.N M → ℂ) : Operators.Ambient g.N → ℂ :=
  reverseScalar g.N M f ∘ ambientShift offset

theorem forwardPhysical_test (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (he : ContainerCellEmbedding g M offset)
    {f : Operators.Ambient g.N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Operators.containerAllowed g.N (container g) g.exclusion) :
    Test (embeddedProblem g M offset center field mode b R) (forwardPhysical g M offset f) := by
  have hshift := shift_supported_forward g M offset center field mode b R he hs
  exact ⟨forward_smooth (shift_smooth hf (-offset)) (shift_compact hc (-offset))
      (fun X hX => (hshift hX).1),
    forward_compact (shift_compact hc (-offset)),
    forward_supported (shift_compact hc (-offset)) hshift⟩

theorem forwardPhysical_symmetric (g : Gas) (M : Length) (offset : R3)
    {f : Operators.Ambient g.N → ℂ}
    (hf : ∀ (σ : Equiv.Perm (Fin g.N)) X, f (Operators.ambientPermute σ X) = f X) :
    ∀ (σ : Equiv.Perm (Fin g.N)) X,
      forwardPhysical g M offset f (fun i => X (σ i)) = forwardPhysical g M offset f X :=
  forward_symmetric (shift_symmetric hf (-offset))

theorem forwardPhysical_derivative (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (hp : Valid (embeddedProblem g M offset center field mode b R))
    {f : Operators.Ambient g.N → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (d : Operators.Direction g.N) (X : Paths.Configuration g.N M)
    (hX : X ∈ translatedDomain g M offset) :
    Operators.torusDerivative g.N M (forwardPhysical g M offset f) d X =
      Operators.ambientDerivative g.N f d (ambientShift (-offset) (canonicalAmbient g.N M X)) := by
  have hcell : X ∈ cell g.N M := hp.2.2.1 (subset_closure hX)
  exact (forward_derivative ((shift_smooth hf (-offset)).differentiable (by simp)) d X hcell).trans
    (shift_derivative f (-offset) d _)

theorem reversePhysical_smooth (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (hp : Valid (embeddedProblem g M offset center field mode b R))
    {f : Paths.Configuration g.N M → ℂ}
    (hf : Test (embeddedProblem g M offset center field mode b R) f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (reversePhysical g M offset f) :=
  shift_smooth (reverse_smooth hf.1 hf.2.1
    (fun _X hX => hp.2.2.1 (subset_closure (hf.2.2 hX)))) offset

theorem reversePhysical_compact (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (hp : Valid (embeddedProblem g M offset center field mode b R))
    {f : Paths.Configuration g.N M → ℂ}
    (hf : Test (embeddedProblem g M offset center field mode b R) f) :
    HasCompactSupport (reversePhysical g M offset f) :=
  shift_compact (reverse_compact hf.2.1
    (fun _X hX => hp.2.2.1 (subset_closure (hf.2.2 hX)))) offset

theorem reversePhysical_supported (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (hp : Valid (embeddedProblem g M offset center field mode b R))
    (he : ContainerCellEmbedding g M offset) {f : Paths.Configuration g.N M → ℂ}
    (hf : Test (embeddedProblem g M offset center field mode b R) f) :
    tsupport (reversePhysical g M offset f) ⊆
      Operators.containerAllowed g.N (container g) g.exclusion :=
  shift_supported_reverse g M offset center field mode b R he
    (reverse_supported hp hf.2.1 hf.2.2)

theorem reversePhysical_symmetric (g : Gas) (M : Length) (offset : R3)
    {f : Paths.Configuration g.N M → ℂ}
    (hf : ∀ (σ : Equiv.Perm (Fin g.N)) X, f (fun i => X (σ i)) = f X) :
    ∀ (σ : Equiv.Perm (Fin g.N)) X,
      reversePhysical g M offset f (Operators.ambientPermute σ X) = reversePhysical g M offset f X :=
  shift_symmetric (reverse_symmetric hf) offset

theorem reversePhysical_at (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (hp : Valid (embeddedProblem g M offset center field mode b R))
    (f : Paths.Configuration g.N M → ℂ) (X : Paths.Configuration g.N M)
    (hX : X ∈ translatedDomain g M offset) :
    reversePhysical g M offset f (ambientShift (-offset) (canonicalAmbient g.N M X)) = f X := by
  change reverseScalar g.N M f
    (ambientShift offset (ambientShift (-offset) (canonicalAmbient g.N M X))) = _
  rw [ambientShift_cancel_neg]
  change (ambientCube g.N M).indicator (f ∘ ambientProjection g.N M) (canonicalAmbient g.N M X) = _
  have hcell : X ∈ cell g.N M := hp.2.2.1 (subset_closure hX)
  rw [Set.indicator_of_mem (canonical_mem_cube hcell)]
  exact congrArg f (ambientProjection_canonical g.N M X)

theorem reversePhysical_derivative (g : Gas) (M : Length) (offset center field : R3)
    (mode : Bool) (b R : ℝ) (hp : Valid (embeddedProblem g M offset center field mode b R))
    {f : Paths.Configuration g.N M → ℂ}
    (hf : Test (embeddedProblem g M offset center field mode b R) f)
    (d : Operators.Direction g.N) (X : Paths.Configuration g.N M)
    (hX : X ∈ translatedDomain g M offset) :
    Operators.ambientDerivative g.N (reversePhysical g M offset f) d
        (ambientShift (-offset) (canonicalAmbient g.N M X)) =
      Operators.torusDerivative g.N M f d X := by
  have hcell : X ∈ cell g.N M := hp.2.2.1 (subset_closure hX)
  have hdiff : Differentiable ℝ
      (fun Z : Operators.Lift g.N => f (Operators.project g.N M Z)) :=
    hf.1.differentiable (by simp)
  rw [reversePhysical, shift_derivative, ambientShift_cancel_neg,
    reverse_derivative hdiff d _ (canonical_mem_cube hcell), ambientProjection_canonical]

end SFLean.Full.W.F2MAG001
