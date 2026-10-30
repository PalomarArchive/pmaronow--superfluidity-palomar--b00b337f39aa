module

public import SFLean.W.AMM30.Permutations
public import OAI.Analysis.HardSphere.Kernels.FiniteKernelPi

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM30
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

theorem piCurry_preserving {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {X : (i : ι) → κ i → Type*}
    [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X)
      (Measure.pi (fun p : (i : ι) × κ i => μ p.1 p.2))
      (Measure.pi (fun i => Measure.pi (μ i))) := by
  let E := MeasurableEquiv.piCurry X
  refine ⟨E.measurable, ?_⟩
  rw [MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq]
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply E.symm.measurable (MeasurableSet.univ_pi hs)]
  have he : E.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s ⟨i,j⟩)) := by
    ext x
    simp [E, MeasurableEquiv.coe_piCurry_symm, Set.mem_pi, Sigma.forall, Sigma.uncurry]
  rw [he, Measure.pi_pi]
  simp only [Measure.pi_pi, Fintype.prod_sigma]

def pointLaw (g : Geometry) : Measure R3 :=
  match g with
  | .torus L => SFLean.Full.Defs.Paths.euclideanLebesgue.restrict
      {x | ∀ c, x c ∈ Ico 0 L.val}
  | .container _ => SFLean.Full.Defs.Paths.euclideanLebesgue

theorem pointLaw_sigmaFinite (g : Geometry) : SigmaFinite (pointLaw g) := by
  have : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  cases g <;> dsimp only [pointLaw] <;> infer_instance

theorem positionLaw_pi (g : Geometry) (N : ℕ) :
    positionLaw g N = Measure.pi (fun _ : Fin N => pointLaw g) := by
  cases g with
  | container U => rfl
  | torus L =>
    have : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
      unfold SFLean.Full.Defs.Paths.euclideanLebesgue
      infer_instance
    change (Measure.pi (fun _ : Fin N => SFLean.Full.Defs.Paths.euclideanLebesgue)).restrict
      (SFLean.Full.Defs.Paths.fundamentalCube N L) = _
    have he : SFLean.Full.Defs.Paths.fundamentalCube N L =
        Set.univ.pi (fun _ : Fin N => {x : R3 | ∀ c, x c ∈ Ico 0 L.val}) := by
      ext X
      simp [SFLean.Full.Defs.Paths.fundamentalCube, Set.mem_pi]
    rw [he, Measure.restrict_pi_pi]
    rfl

def splitStart (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (X : Start a.q.N)
    (c : Option (Fin (a.nstar+1))) : Start (blockSize a o c) :=
  fun j => X (blockEquiv a o ho ⟨c,j⟩)

theorem splitStart_preserving (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (g : Geometry) :
    MeasurePreserving (splitStart a o ho) (positionLaw g a.q.N)
      (Measure.pi (fun c => positionLaw g (blockSize a o c))) := by
  have : SigmaFinite (pointLaw g) := pointLaw_sigmaFinite g
  simp only [positionLaw_pi]
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin a.q.N => R3) (blockEquiv a o ho)
  have hE := (measurePreserving_piCongrLeft
    (fun _ : Fin a.q.N => pointLaw g) (blockEquiv a o ho)).symm E
  have hC := piCurry_preserving (fun (c : Option (Fin (a.nstar+1)))
    (_ : Fin (blockSize a o c)) => pointLaw g)
  exact hC.comp hE

theorem lintegral_species_product (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (ho : occupationTotal a o ≤ a.q.N) (g : Geometry)
    (F : ∀ c, Start (blockSize a o c) → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    (∫⁻ X, ∏ c, F c (splitStart a o ho X c) ∂positionLaw g a.q.N) =
      ∏ c, ∫⁻ X, F c X ∂positionLaw g (blockSize a o c) := by
  have (c : Option (Fin (a.nstar+1))) : SigmaFinite (positionLaw g (blockSize a o c)) := by
    rw [positionLaw_pi]
    have : SigmaFinite (pointLaw g) := pointLaw_sigmaFinite g
    infer_instance
  have hm : Measurable (fun X : ∀ c, Start (blockSize a o c) => ∏ c, F c (X c)) :=
    Finset.measurable_prod _ (fun c _ => (hF c).comp (measurable_pi_apply c))
  rw [(splitStart_preserving a o ho g).lintegral_comp hm]
  exact OAI.HardSphere.Comparison.lintegral_finite_prod _ F hF

theorem lintegral_block_product {ι C X : Type*} [Fintype ι] [Fintype C]
    [MeasurableSpace X] (d : C → ℕ) (e : ((c : C) × Fin (d c)) ≃ ι)
    (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
    (F : ∀ c, (Fin (d c) → X) → ℝ≥0∞) (hF : ∀ c, Measurable (F c)) :
    (∫⁻ w, ∏ c, F c (fun j => w (e ⟨c,j⟩)) ∂Measure.pi μ) =
      ∏ c, ∫⁻ w, F c w ∂Measure.pi (fun j => μ (e ⟨c,j⟩)) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : ι => X) e
  have hE := (measurePreserving_piCongrLeft μ e).symm E
  have hC := piCurry_preserving (fun c (j : Fin (d c)) => μ (e ⟨c,j⟩))
  have h := hC.comp hE
  have hm : Measurable (fun w : ∀ c, Fin (d c) → X => ∏ c, F c (w c)) :=
    Finset.measurable_prod _ (fun c _ => (hF c).comp (measurable_pi_apply c))
  calc
    _ = ∫⁻ w, ∏ c, F c (w c) ∂Measure.pi (fun c => Measure.pi (fun j => μ (e ⟨c,j⟩))) := by
      exact h.lintegral_comp hm
    _ = _ := OAI.HardSphere.Comparison.lintegral_finite_prod _ F hF

end SFLean.Full.W.AMM30
