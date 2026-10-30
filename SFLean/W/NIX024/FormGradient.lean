module

public import SFLean.W.NIX024.InsertionMap

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal Topology ComplexConjugate

namespace SFLean.Full.W.NIX024

open SFLean.Full.Operators SFLean.Full.Normal

theorem changeLawEquiv_toLp {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) {f : α → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp f 2 ν) :
    changeLawEquiv μ ν h (hf.toLp f) = hg.toLp f := by
  subst ν
  rfl

def donorJetMap (n : ℕ) (L : Length) :
    TorusJet n L →L[ℂ] OAI.HardSphere.Jet n L :=
  ((scalarLawEquiv n L).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (PiLp.proj 2 (fun _ : Option (Direction n) => TorusL2 n L) none)).prod
    (ContinuousLinearMap.pi fun p =>
      (scalarLawEquiv n L).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (PiLp.proj 2 (fun _ : Option (Direction n) => TorusL2 n L) (some p)))

theorem donorJetMap_mem_smooth {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet n L}
    (hu : u ∈ torusSmoothJets n L a) :
    donorJetMap n L u ∈ Set.range (OAI.HardSphere.SmoothTest.jet (N := n) (L := L) (a := a)) := by
  rcases hu with ⟨f, hf, hc, ha, _, h0, hg, rfl⟩
  have h0' : MemLp f 2 (MeasureSpace.volume : Measure (Configuration n L)) := by
    simpa only [torusLaw_eq] using h0
  have hg' : ∀ p, MemLp (OAI.HardSphere.coordDerivative n L f p) 2
      (MeasureSpace.volume : Measure (Configuration n L)) := by
    intro p
    change MemLp (torusDerivative n L f p) 2 _
    simpa only [torusLaw_eq] using hg p
  let t : OAI.HardSphere.SmoothTest n L a := {
    toFun := f
    smooth := hf
    compact := hc
    support_allowed := fun X hX i j hij => ha hX i j (ne_of_lt hij)
    memLp := h0'
    partial_memLp := hg' }
  refine ⟨t, ?_⟩
  apply Prod.ext
  · exact (changeLawEquiv_toLp (torusLaw_eq n L) h0 h0').symm
  · funext p
    exact (changeLawEquiv_toLp (torusLaw_eq n L) (hg p) (hg' p)).symm

theorem donorJetMap_mem_domain {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet n L}
    (hu : u ∈ torusFormDomain n L a) :
    donorJetMap n L u ∈ OAI.HardSphere.dirichletDomain n L a :=
  map_mem_closure (donorJetMap n L).continuous hu fun _ h => donorJetMap_mem_smooth h

theorem donor_distribution {n : ℕ} {L : Length} {a : ℝ}
    {u : OAI.HardSphere.Jet n L} (hu : u ∈ OAI.HardSphere.dirichletDomain n L a)
    (τ : Configuration n L → ℂ)
    (hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => τ (project n L Y)))
    (p : Direction n) :
    Integrable (fun Z => u.1 Z * torusDerivative n L τ p Z)
      (MeasureSpace.volume : Measure (Configuration n L)) ∧
    Integrable (fun Z => u.2 p Z * τ Z)
      (MeasureSpace.volume : Measure (Configuration n L)) ∧
    (∫ Z, u.1 Z * torusDerivative n L τ p Z
      ∂(MeasureSpace.volume : Measure (Configuration n L))) =
      -(∫ Z, u.2 p Z * τ Z ∂(MeasureSpace.volume : Measure (Configuration n L))) := by
  have hτc : Continuous τ := OAI.HardSphere.continuous_of_continuous_lift hτ.continuous
  have hdc : Continuous (torusDerivative n L τ p) :=
    OAI.HardSphere.continuous_coordDerivative hτ p
  have hτ2 : MemLp τ 2 (MeasureSpace.volume : Measure (Configuration n L)) :=
    hτc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace τ)
  have hd2 : MemLp (torusDerivative n L τ p) 2
      (MeasureSpace.volume : Measure (Configuration n L)) :=
    hdc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨(Lp.memLp u.1).integrable_mul hd2, (Lp.memLp (u.2 p)).integrable_mul hτ2, ?_⟩
  let q : OAI.HardSphere.smoothAlgebra n L :=
    ⟨⟨fun Z => conj (τ Z), hτc.star⟩, Complex.conjCLE.contDiff.comp hτ⟩
  have hw := OAI.HardSphere.weak_derivative hu q p
  have hfirst : inner ℂ (ContinuousMap.toLp 2
      (MeasureSpace.volume : Measure (Configuration n L)) ℂ q.val) (u.2 p) =
      ∫ Z, u.2 p Z * τ Z ∂(MeasureSpace.volume : Measure (Configuration n L)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
      (MeasureSpace.volume : Measure (Configuration n L)) q.val] with Z hZ
    rw [hZ, RCLike.inner_apply]
    simp only [q, ContinuousMap.coe_mk, starRingEnd_self_apply]
  have hsecond : inner ℂ (ContinuousMap.toLp 2
      (MeasureSpace.volume : Measure (Configuration n L)) ℂ
        (OAI.HardSphere.smoothPartial q p)) u.1 =
      ∫ Z, u.1 Z * torusDerivative n L τ p Z
        ∂(MeasureSpace.volume : Measure (Configuration n L)) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
      (MeasureSpace.volume : Measure (Configuration n L))
        (OAI.HardSphere.smoothPartial q p)] with Z hZ
    rw [hZ, RCLike.inner_apply]
    change u.1 Z * conj (OAI.HardSphere.coordDerivative n L (fun Z => conj (τ Z)) p Z) = _
    rw [OAI.HardSphere.coordDerivative_conj (hτ.differentiable (by simp))]
    simp only [starRingEnd_self_apply]
    rfl
  rw [hfirst, hsecond] at hw
  exact eq_neg_of_add_eq_zero_right hw

theorem hasWeakGradient_of_donorJetMap_mem {n : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet n L}
    (hu : donorJetMap n L u ∈ OAI.HardSphere.dirichletDomain n L a) :
    HasWeakGradient n L (fun X => scalar u X) (gradient u) := by
  refine ⟨Lp.memLp (scalar u), ?_⟩
  intro τ hτ p
  have hd := donor_distribution hu τ hτ p
  have hscalar := coe_scalarLawEquiv (scalar u)
  have hgrad := coe_scalarLawEquiv (gradient u p)
  have heq₁ : (fun Z => (donorJetMap n L u).1 Z * torusDerivative n L τ p Z) =ᵐ[torusLaw n L]
      (fun Z => scalar u Z * torusDerivative n L τ p Z) := by
    filter_upwards [hscalar] with Z hZ
    exact congrArg (fun z => z * torusDerivative n L τ p Z) hZ
  have heq₂ : (fun Z => (donorJetMap n L u).2 p Z * τ Z) =ᵐ[torusLaw n L]
      (fun Z => gradient u p Z * τ Z) := by
    filter_upwards [hgrad] with Z hZ
    exact congrArg (fun z => z * τ Z) hZ
  have hd₁ : Integrable (fun Z => (donorJetMap n L u).1 Z * torusDerivative n L τ p Z)
      (torusLaw n L) := by simpa only [torusLaw_eq] using hd.1
  have hd₂ : Integrable (fun Z => (donorJetMap n L u).2 p Z * τ Z) (torusLaw n L) := by
    simpa only [torusLaw_eq] using hd.2.1
  refine ⟨hd₁.congr heq₁, hd₂.congr heq₂, ?_⟩
  rw [← integral_congr_ae heq₁, ← integral_congr_ae heq₂]
  simpa only [torusLaw_eq] using hd.2.2

theorem form_hasWeakGradient {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet n L}
    (hu : u ∈ torusFormDomain n L a) :
    HasWeakGradient n L (fun X => scalar u X) (gradient u) :=
  hasWeakGradient_of_donorJetMap_mem (donorJetMap_mem_domain hu)

theorem form_eq_functionJet {n : ℕ} {L : Length} {a : ℝ} {u : TorusJet n L}
    (hu : u ∈ torusFormDomain n L a) : u = functionJet n L (fun X => scalar u X) := by
  rw [functionJet_eq (form_hasWeakGradient hu)]
  apply PiLp.ext
  intro p
  cases p with
  | none => exact Lp.ext (MemLp.coeFn_toLp (Lp.memLp (scalar u))).symm
  | some p => rfl

theorem hasWeakGradient_congr_ae {n : ℕ} {L : Length}
    {f h : Configuration n L → ℂ} {g : Direction n → TorusL2 n L}
    (hf : f =ᵐ[torusLaw n L] h) (hw : HasWeakGradient n L f g) :
    HasWeakGradient n L h g := by
  refine ⟨hw.1.ae_eq hf, ?_⟩
  intro τ hτ p
  have hp := hw.2 τ hτ p
  have he : (fun Z => f Z * torusDerivative n L τ p Z) =ᵐ[torusLaw n L]
      (fun Z => h Z * torusDerivative n L τ p Z) := by
    filter_upwards [hf] with Z hZ
    rw [hZ]
  exact ⟨hp.1.congr he, hp.2.1, (integral_congr_ae he).symm.trans hp.2.2⟩

theorem eq_functionJet_of_weakGradient {n : ℕ} {L : Length}
    {u : TorusJet n L} {f : Configuration n L → ℂ}
    (hf : (fun Z => scalar u Z) =ᵐ[torusLaw n L] f)
    (hw : HasWeakGradient n L f (gradient u)) : u = functionJet n L f := by
  rw [functionJet_eq hw]
  apply PiLp.ext
  intro p
  cases p with
  | none => exact Lp.ext (hf.trans (MemLp.coeFn_toLp hw.1).symm)
  | some p => rfl

end SFLean.Full.W.NIX024
