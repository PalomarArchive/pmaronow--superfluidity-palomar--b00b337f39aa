module

public import SFLean.W.CFIX.Sparse.Counts
public import SFLean.W.THW045.Sector

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL
open SFLean.Full.W.THW045

theorem euclidean_sigmaFinite : SigmaFinite euclideanLaw := by
  unfold euclideanLaw
  rw [realLaw_eq_lebesgue]
  infer_instance

def gridBase (l : ℝ) (v : Site) : Point := fun c => (v c : ℝ)*l

theorem gridCell_eq_pi (l : ℝ) (v : Site) :
    gridCell l v = univ.pi (fun c => Ico (gridBase l v c) (gridBase l v c + l)) := by
  ext x
  simp only [gridCell, mem_ofPred_eq, mem_univ_pi, mem_Ico, gridBase]
  simp only [add_mul, one_mul]

theorem gridIndex_fiber (l : ℝ) (hl : 0 < l) (v : Site) :
    {x : Point | gridIndex l x = v} = gridCell l v := by
  ext x
  simp only [gridIndex, gridCell, mem_ofPred_eq, funext_iff, Int.floor_eq_iff]
  apply forall_congr'
  intro c
  rw [le_div_iff₀ hl, div_lt_iff₀ hl]

theorem gridCell_restrict (l : ℝ) (v : Site) :
    euclideanLaw.restrict (gridCell l v) = euclideanLaw.restrict (cube (gridBase l v) l) := by
  rw [gridCell_eq_pi, euclideanLaw, realLaw_eq_lebesgue, Measure.restrict_pi_pi]
  have h := cube_restrict_eq_pi (gridBase l v) l
  rw [euclideanLaw, realLaw_eq_lebesgue] at h
  rw [h]
  simp only [restrict_Ico_eq_restrict_Icc]

def gridSector {j : ℕ} (l : ℝ) (σ : Fin j → Site) : Set (Config j) :=
  {X | ∀ i, gridIndex l (X i) = σ i}

theorem gridSector_measurable {j : ℕ} (l : ℝ) (σ : Fin j → Site) :
    MeasurableSet (gridSector l σ) := by
  change MeasurableSet {X : Config j | ∀ i, gridIndex l (X i) = σ i}
  simpa only [Set.ofPred_forall, Function.comp_apply] using
    MeasurableSet.iInter (fun i : Fin j => measurableSet_eq_fun
      ((measurable_gridIndex l).comp (measurable_pi_apply i)) measurable_const)

theorem gridSector_restrict {j : ℕ} (U : Set Point) (l : ℝ) (hl : 0 < l)
    (σ : Fin j → Site) :
    (configLaw (.container U) j).restrict (gridSector l σ) =
      sectorLaw (gridBase l ∘ σ) l := by
  let := euclidean_sigmaFinite
  have he : gridSector l σ = univ.pi (fun i => gridCell l (σ i)) := by
    ext X
    simp only [gridSector, mem_ofPred_eq, mem_univ_pi, ← gridIndex_fiber l hl]
  rw [he]
  unfold configLaw pointLaw sectorLaw
  rw [Measure.restrict_pi_pi]
  simp only [gridCell_restrict, Function.comp_apply]

theorem sum_grid_sectorLaw (U : Set Point) (j : ℕ) (l : ℝ) (hl : 0 < l) :
    Measure.sum (fun σ : Fin j → Site => sectorLaw (gridBase l ∘ σ) l) =
      configLaw (.container U) j := by
  have hd : Pairwise (fun σ τ : Fin j → Site => Disjoint (gridSector l σ) (gridSector l τ)) := by
    intro σ τ hστ
    apply Set.disjoint_left.mpr
    intro X hσ hτ
    exact hστ (funext fun i => (hσ i).symm.trans (hτ i))
  have hu : (⋃ σ : Fin j → Site, gridSector l σ) = univ := by
    ext X
    simp only [mem_iUnion, gridSector, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨fun i => gridIndex l (X i), fun _ => rfl⟩
  have h := Measure.restrict_iUnion (μ := configLaw (.container U) j) hd
    (gridSector_measurable l)
  rw [hu, Measure.restrict_univ] at h
  simpa only [gridSector_restrict U l hl] using h.symm

theorem ae_gridSector {j : ℕ} (l : ℝ) (hl : 0 < l) (σ : Fin j → Site) :
    ∀ᵐ X ∂sectorLaw (gridBase l ∘ σ) l, X ∈ gridSector l σ := by
  rw [← gridSector_restrict univ l hl]
  exact ae_restrict_mem (gridSector_measurable l σ)

theorem cube_mass (c : Point) (l : ℝ) (hl : 0 < l) :
    (euclideanLaw.restrict (cube c l)).real univ = l^3 := by
  rw [cube_restrict_eq_pi, realLaw_eq_lebesgue, Measure.real, Measure.pi_univ]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal hl.le]

end SFLean.Full.W.CFIX
