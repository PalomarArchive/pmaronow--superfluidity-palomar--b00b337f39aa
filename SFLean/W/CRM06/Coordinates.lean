module

public import SFLean.Full.Contrib.CRM.OpenDomain
public import SFLean.W.THW018.CarrierBasic

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff
namespace SFLean.Full.W.CRM06
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CRM

/-- Flattening retains the order of the particle and spatial indices. -/
def flatEquiv (j : ℕ) : Config j ≃L[ℝ] SFLean.Full.Contrib.BHYP.Euclidean (Direction j) where
  toFun := flatten j
  invFun x := fun i c => x (i,c)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1))
  continuous_invFun := continuous_pi fun i => continuous_pi fun c =>
    PiLp.continuous_apply 2 _ (i,c)

@[simp] theorem flatEquiv_apply (j : ℕ) (X : Config j) : flatEquiv j X = flatten j X := rfl

@[simp] theorem flatEquiv_symm_apply (j : ℕ)
    (x : SFLean.Full.Contrib.BHYP.Euclidean (Direction j)) (i : Fin j) (c : Fin 3) :
    (flatEquiv j).symm x i c = x (i,c) := rfl

theorem flatDomain_open (U : Set Point) (hg : geometryValid (.container U)) (r : ℝ) (j : ℕ) :
    IsOpen (flatDomain U r j) :=
  (flatEquiv j).toHomeomorph.isOpenMap _
    (SFLean.Full.W.THW018.allowed_isOpen (.container U) hg r j)

theorem flat_inverse_preserving (h : FlatLawStatement) (U : Set Point) (j : ℕ) :
    MeasurePreserving (flatEquiv j).symm (SFLean.Full.Contrib.BHYP.euclideanLaw (Direction j))
      (configLaw (.container U) j) :=
  (h U j).symm (flatEquiv j).toHomeomorph.toMeasurableEquiv

/-- The unitary is composition with the inverse flattening map. -/
def scalarEquiv (h : FlatLawStatement) (U : Set Point) (j : ℕ) :
    Scalar (.container U) j ≃ₗᵢ[ℂ] SFLean.Full.Contrib.BHYP.EuclideanL2 (Direction j) where
  toLinearEquiv :=
    { __ := Lp.compMeasurePreservingₗ ℂ (flatEquiv j).symm (flat_inverse_preserving h U j)
      invFun := Lp.compMeasurePreserving (flatEquiv j) (h U j)
      left_inv := by
        intro f
        change Lp.compMeasurePreserving (flatEquiv j) (h U j)
          (Lp.compMeasurePreserving (flatEquiv j).symm (flat_inverse_preserving h U j) f) = f
        rw [← Lp.compMeasurePreserving_comp_apply]
        convert Lp.compMeasurePreserving_id_apply f using 1
        congr 2
      right_inv := by
        intro f
        change Lp.compMeasurePreserving (flatEquiv j).symm (flat_inverse_preserving h U j)
          (Lp.compMeasurePreserving (flatEquiv j) (h U j) f) = f
        rw [← Lp.compMeasurePreserving_comp_apply]
        convert Lp.compMeasurePreserving_id_apply f using 1
        congr 2 }
  norm_map' f := Lp.norm_compMeasurePreserving f (flat_inverse_preserving h U j)

theorem scalarEquiv_ae (h : FlatLawStatement) (U : Set Point) (j : ℕ)
    (f : Scalar (.container U) j) :
    scalarEquiv h U j f =ᵐ[SFLean.Full.Contrib.BHYP.euclideanLaw (Direction j)]
      fun x => f ((flatEquiv j).symm x) :=
  Lp.coeFn_compMeasurePreserving f (flat_inverse_preserving h U j)

theorem scalarEquiv_flat_ae (h : FlatLawStatement) (U : Set Point) (j : ℕ)
    (f : Scalar (.container U) j) :
    ∀ᵐ X ∂configLaw (.container U) j, scalarEquiv h U j f (flatten j X) = f X := by
  filter_upwards [(h U j).quasiMeasurePreserving.ae (scalarEquiv_ae h U j f)] with X hX
  exact hX

def optionEquiv (U : Set Point) (j : ℕ) :
    (Option (Direction j) → Scalar (.container U) j) ≃L[ℂ] Jet (.container U) j where
  toLinearEquiv := LinearEquiv.piOptionEquivProd ℂ
  continuous_toFun := (continuous_apply none).prodMk
    (continuous_pi fun p => continuous_apply (some p))
  continuous_invFun := continuous_pi fun p => by
    cases p with
    | none => exact continuous_fst
    | some p => exact (continuous_apply p).comp continuous_snd

/-- Apply the same scalar unitary to the value and every derivative. -/
def jetEquiv (h : FlatLawStatement) (U : Set Point) (j : ℕ) :
    Jet (.container U) j ≃L[ℂ]
      SFLean.Full.Operators.FormJet (SFLean.Full.Contrib.BHYP.EuclideanL2 (Direction j))
        (Direction j) :=
  (optionEquiv U j).symm.trans
    ((ContinuousLinearEquiv.piCongrRight (fun _ : Option (Direction j) =>
      (scalarEquiv h U j).toContinuousLinearEquiv)).trans
      (PiLp.continuousLinearEquiv 2 ℂ _).symm)

@[simp] theorem jetEquiv_scalar (h : FlatLawStatement) (U : Set Point) (j : ℕ)
    (u : Jet (.container U) j) :
    SFLean.Full.Operators.scalar (jetEquiv h U j u) = scalarEquiv h U j u.1 := rfl

@[simp] theorem jetEquiv_gradient (h : FlatLawStatement) (U : Set Point) (j : ℕ)
    (u : Jet (.container U) j) (p : Direction j) :
    SFLean.Full.Operators.gradient (jetEquiv h U j u) p = scalarEquiv h U j (u.2 p) := rfl

theorem jetEquiv_kinetic (h : FlatLawStatement) (U : Set Point) (j : ℕ)
    (u : Jet (.container U) j) :
    SFLean.Full.Operators.kinetic (jetEquiv h U j u) = kinetic u := by
  simp only [SFLean.Full.Operators.kinetic, jetEquiv_gradient,
    LinearIsometryEquiv.norm_map, kinetic]

theorem scalarEquiv_toLp (h : FlatLawStatement) (U : Set Point) (j : ℕ)
    {f : Config j → ℂ} (hf : MemLp f 2 (configLaw (.container U) j)) :
    scalarEquiv h U j (hf.toLp f) =
      (hf.comp_measurePreserving (flat_inverse_preserving h U j)).toLp
        (f ∘ (flatEquiv j).symm) := rfl

theorem flatEquiv_basis (j : ℕ) (p : Direction j) :
    flatEquiv j (Pi.single p.1 (Pi.single p.2 1)) =
      EuclideanSpace.basisFun (Direction j) ℝ p := by
  ext q
  simp only [flatEquiv_apply, flatten, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, Pi.single_apply]
  by_cases h₁ : q.1 = p.1 <;> by_cases h₂ : q.2 = p.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

theorem flatEquiv_symm_basis (j : ℕ) (p : Direction j) :
    (flatEquiv j).symm (EuclideanSpace.basisFun (Direction j) ℝ p) =
      Pi.single p.1 (Pi.single p.2 1) := by
  rw [← flatEquiv_basis, (flatEquiv j).symm_apply_apply]

theorem derivative_to_flat (j : ℕ) {f : Config j → ℂ} (hf : Differentiable ℝ f)
    (p : Direction j) :
    SFLean.Full.Contrib.BHYP.euclideanDerivative (Direction j) (f ∘ (flatEquiv j).symm) p =
      derivative j f p ∘ (flatEquiv j).symm := by
  funext x
  unfold SFLean.Full.Contrib.BHYP.euclideanDerivative
  rw [fderiv_comp x (hf _) (flatEquiv j).symm.differentiableAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  change fderiv ℝ f ((flatEquiv j).symm x)
    ((flatEquiv j).symm (EuclideanSpace.basisFun (Direction j) ℝ p)) = _
  rw [flatEquiv_symm_basis]
  rfl

theorem derivative_from_flat (j : ℕ)
    {f : SFLean.Full.Contrib.BHYP.Euclidean (Direction j) → ℂ}
    (hf : Differentiable ℝ f) (p : Direction j) :
    derivative j (f ∘ flatEquiv j) p =
      SFLean.Full.Contrib.BHYP.euclideanDerivative (Direction j) f p ∘ flatEquiv j := by
  funext X
  unfold derivative
  rw [fderiv_comp X (hf _) (flatEquiv j).differentiableAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv]
  change fderiv ℝ f (flatEquiv j X)
    (flatEquiv j (Pi.single p.1 (Pi.single p.2 1))) = _
  rw [flatEquiv_basis]
  rfl

end SFLean.Full.W.CRM06
