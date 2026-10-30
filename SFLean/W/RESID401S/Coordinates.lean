module

public import SFLean.W.CFD04.Core
public import SFLean.Full.Contrib.RESID301.Transport
public import SFLean.W.THW005.FormPair

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID401S
open Operators Contrib Contrib.CFD Thermal.Energy

section Abstract
variable {H K ι κ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Fintype ι] [Fintype κ]

omit [CompleteSpace H] [CompleteSpace K] [Fintype ι] [Fintype κ] in
theorem scalar_carrier_map (E : Set (FormJet H ι)) (D : Set (FormJet K κ))
    (S : H →L[ℂ] K) (T : FormJet H ι → FormJet K κ)
    (hs : ∀ u, scalar (T u) = S (scalar u)) (hd : ∀ u ∈ E, T u ∈ D) :
    ∀ f ∈ physicalSpace E, S f ∈ physicalSpace D := by
  change physicalSpace E ≤ (physicalSpace D).comap S.toLinearMap
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro _ ⟨u, hu, rfl⟩
    change S (scalar u) ∈ physicalSpace D
    rw [← hs]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨T u, hd u hu, rfl⟩)
  · exact (Submodule.isClosed_topologicalClosure _).preimage S.continuous

def scalarCarrierEquiv (E : Set (FormJet H ι)) (D : Set (FormJet K κ))
    (S : H ≃ₗᵢ[ℂ] K) (T : FormJet H ι ≃L[ℂ] FormJet K κ)
    (hs : ∀ u, scalar (T u) = S (scalar u)) (hd : ∀ u, T u ∈ D ↔ u ∈ E) :
    physicalSpace E ≃ₗᵢ[ℂ] physicalSpace D := by
  have hback (v : FormJet K κ) : scalar (T.symm v) = S.symm (scalar v) := by
    apply S.injective
    rw [S.apply_symm_apply, ← hs, T.apply_symm_apply]
  refine
    { toLinearEquiv :=
        { toFun := fun f => ⟨S f, scalar_carrier_map E D S.toLinearIsometry.toContinuousLinearMap T hs
              (fun u hu => (hd u).mpr hu) f f.property⟩
          invFun := fun g => ⟨S.symm g, scalar_carrier_map D E S.symm.toLinearIsometry.toContinuousLinearMap T.symm
              hback (fun v hv => (hd (T.symm v)).mp (by simpa using hv)) g g.property⟩
          left_inv := fun f => Subtype.ext (S.symm_apply_apply f)
          right_inv := fun g => Subtype.ext (S.apply_symm_apply g)
          map_add' := fun f g => Subtype.ext (S.map_add f g)
          map_smul' := fun c f => Subtype.ext (S.map_smul c f) }
      norm_map' := fun f => S.norm_map f }

end Abstract

def nativeJetEquiv (q : SUPC.Job) (J : ℕ) :
    THW007.HilbertJet (energy q).geometry J ≃L[ℂ] ContainerJet J :=
  (THW007.jetEquiv (energy q).geometry J).trans
    (CFD04.jetTransport (SUPC.region q) J)

theorem nativeJet_scalar (q : SUPC.Job) (J : ℕ)
    (u : THW007.HilbertJet (energy q).geometry J) :
    scalar (nativeJetEquiv q J u) =
      CFD04.scalarTransport (SUPC.region q) J (scalar u) := rfl

theorem nativeJet_domain (q : SUPC.Job) (J : ℕ)
    (u : THW007.HilbertJet (energy q).geometry J) :
    nativeJetEquiv q J u ∈ containerFormDomain J (SUPC.region q) (radius (energy q)) ↔
      u ∈ RESID301.nativeDomain q J := by
  change CFD04.jetTransport (SUPC.region q) J (THW007.jetEquiv (energy q).geometry J u) ∈
      containerFormDomain J (SUPC.region q) (radius (energy q)) ↔
    THW007.jetEquiv (energy q).geometry J u ∈
      formDomain (energy q).geometry (radius (energy q)) J univ true
  rw [← CFD04.jetTransport_formDomain (SUPC.region q) J (radius (energy q))]
  exact (CFD04.jetTransport (SUPC.region q) J).injective.mem_set_image

def nativeCarrierEquiv (q : SUPC.Job) (J : ℕ) :=
  scalarCarrierEquiv (H := Scalar (energy q).geometry J) (K := ContainerL2 J)
    (ι := Thermal.Energy.Direction J) (κ := Operators.Direction J)
    (RESID301.nativeDomain q J : Set _)
    (containerFormDomain J (SUPC.region q) (radius (energy q)))
    (CFD04.scalarTransport (SUPC.region q) J) (nativeJetEquiv q J)
    (nativeJet_scalar q J) (nativeJet_domain q J)

theorem nativeCarrier_coe (q : SUPC.Job) (J : ℕ) (f : RESID301.nativeSpace q J) :
    (nativeCarrierEquiv q J f : ContainerL2 J) =
      CFD04.scalarTransport (SUPC.region q) J f.val := rfl

theorem nativeCarrier_rep (q : SUPC.Job) (J : ℕ) (f : RESID301.nativeSpace q J) :
    ∀ᵐ X ∂ambientLaw J, (nativeCarrierEquiv q J f : ContainerL2 J) X =
      f.val (CFD04.coordinates J X) :=
  CFD04.scalarTransport_rep (SUPC.region q) J f.val

theorem nativeJet_potential_integrable (q : SUPC.Job) (J : ℕ)
    (W : Defs.Paths.R3 → ℝ) (hW : boundedField (fieldOnCell W))
    (u : THW007.HilbertJet (energy q).geometry J) :
    Integrable (fun X => CFD23.coordinateField J (fieldOnCell W) X *
      ‖scalar (nativeJetEquiv q J u) X‖ ^ 2) (ambientLaw J) ∧
    Integrable (fun X => particleSum (fieldOnCell W) X *
      ‖(THW007.jetEquiv (energy q).geometry J u).1 X‖ ^ 2)
      (configLaw (energy q).geometry J) := by
  have hi := THW005.potential_integrable hW (THW007.jetEquiv (energy q).geometry J u)
  refine ⟨?_, hi⟩
  apply ((CFD04.coordinates_preserving J).integrable_comp_of_integrable hi.neg).congr
  filter_upwards [CFD04.scalarTransport_rep (SUPC.region q) J (scalar u)] with X hX
  change -(particleSum (fieldOnCell W) (CFD04.coordinates J X) *
    ‖scalar u (CFD04.coordinates J X)‖ ^ 2) = _
  rw [nativeJet_scalar, hX, ← neg_mul]
  rfl

theorem nativeJet_energy (q : SUPC.Job) (J : ℕ) (W : Defs.Paths.R3 → ℝ)
    (_hW : boundedField (fieldOnCell W))
    (u : THW007.HilbertJet (energy q).geometry J) :
    BHYP.scalarForm (ambientLaw J) (fun _ : Operators.Direction J => 1)
      (CFD23.coordinateField J (fieldOnCell W)) (nativeJetEquiv q J u) =
    fieldEnergy (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J u) := by
  have hv : (∫ X, CFD23.coordinateField J (fieldOnCell W) X *
      ‖scalar (nativeJetEquiv q J u) X‖ ^ 2 ∂ambientLaw J) =
      -potential (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J u) := by
    calc
      _ = ∫ X, -particleSum (fieldOnCell W) (CFD04.coordinates J X) *
          ‖scalar u (CFD04.coordinates J X)‖ ^ 2 ∂ambientLaw J := by
        apply integral_congr_ae
        filter_upwards [CFD04.scalarTransport_rep (SUPC.region q) J (scalar u)] with X hX
        rw [nativeJet_scalar, hX]
        rfl
      _ = -potential (fieldOnCell W) (THW007.jetEquiv (energy q).geometry J u) := by
        simp_rw [neg_mul]
        rw [integral_neg]
        exact congrArg Neg.neg ((CFD04.coordinates_preserving J).integral_comp
          (CFD04.coordinateEquiv J).measurableEmbedding
          (fun X : Config J => particleSum (fieldOnCell W) X * ‖scalar u X‖ ^ 2))
  simp only [BHYP.scalarForm, one_mul]
  rw [hv]
  change Operators.kinetic (CFD04.jetTransport (SUPC.region q) J
    (THW007.jetEquiv (energy q).geometry J u)) + _ = _
  rw [CFD04.jetTransport_kinetic]
  rfl

end SFLean.Full.W.RESID401S
