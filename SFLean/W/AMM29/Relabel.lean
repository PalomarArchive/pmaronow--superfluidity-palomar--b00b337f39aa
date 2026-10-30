module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.W.PATH030.StartLaw

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped BigOperators ENNReal
namespace SFLean.Full.W.AMM29
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Slab SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3 Time Start)

theorem colorAllowed_relabel {X : Type*} [MeasurableSpace X] {N C : ℕ}
    (B : ColorGeometry X N C) (σ : Assignment N C) (p : Equiv.Perm (Fin N))
    (x : Fin N → X) :
    (fun i => x (p i)) ∈ colorAllowed B (fun i => σ (p i)) ↔ x ∈ colorAllowed B σ := by
  constructor
  · rintro ⟨h₀, hp, hm⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      simpa using h₀ (p.symm i) (by simpa using hi)
    · intro i j hij hi hj
      simpa using hp (p.symm i) (p.symm j)
        (fun h => hij (p.symm.injective h)) (by simpa using hi) (by simpa using hj)
    · intro i n hi
      simpa using hm (p.symm i) n (by simpa using hi)
  · rintro ⟨h₀, hp, hm⟩
    exact ⟨fun i hi => h₀ (p i) hi,
      fun i j hij hi hj => hp (p i) (p j) (fun h => hij (p.injective h)) hi hj,
      fun i n hi => hm (p i) n hi⟩

theorem timePotential_relabel (N : ℕ) (W : R3 → ℝ) (p : Equiv.Perm (Fin N))
    (w : Fin N → Path 1) :
    timePotential W (SFLean.Full.W.F2SAN005.assemblePaths N (fun i => w (p i))) =
      timePotential W (SFLean.Full.W.F2SAN005.assemblePaths N w) := by
  have hs : (fun u : ℝ => ∑ i, W (w (p i) (clampTime u) 0)) =
      (fun u : ℝ => ∑ i, W (w i (clampTime u) 0)) := by
    funext u
    exact Equiv.sum_comp p (fun i => W (w i (clampTime u) 0))
  exact congrArg (fun f : ℝ → ℝ =>
    if Integrable f timeLaw then ∫ u, f u ∂timeLaw else 0) hs

theorem setLIntegral_pi_relabel {I X : Type*} [Fintype I] [MeasurableSpace X]
    (μ : I → Measure X) [∀ i, SigmaFinite (μ i)] (p : Equiv.Perm I)
    (S : Set (I → X)) (F : (I → X) → ℝ≥0∞) :
    (∫⁻ w in S, F w ∂Measure.pi (fun i => μ (p i))) =
      ∫⁻ w in {w | (fun i => w (p i)) ∈ S}, F (fun i => w (p i)) ∂Measure.pi μ := by
  have h := (measurePreserving_piCongrLeft μ p).symm.setLIntegral_comp_preimage_emb
    (MeasurableEquiv.piCongrLeft (fun _ : I => X) p).symm.measurableEmbedding F S
  exact h.symm

theorem mixedFieldKernel_relabel (a : Application) (W : R3 → ℝ) (u : ℝ)
    (σ : Assignment a.q.N (a.nstar+1)) (p : Equiv.Perm (Fin a.q.N))
    (X Y : Start a.q.N) :
    mixedFieldKernel a W u (fun i => σ (p i)) (fun i => X (p i)) (fun i => Y (p i)) =
      mixedFieldKernel a W u σ X Y := by
  have hg := Equiv.sum_comp p (fun i : Fin a.q.N =>
    match σ i with | none => (0 : ℝ) | some n => a.pathJob.geometry.gap n)
  have hgap : sectorGap a.pathJob.geometry (fun i => σ (p i)) = sectorGap a.pathJob.geometry σ := by
    dsimp only [sectorGap]
    convert hg using 1
    · apply Finset.sum_congr (by ext; simp)
      intro i _
      cases σ (p i) <;> rfl
    · apply Finset.sum_congr (by ext; simp)
      intro i _
      cases σ i <;> rfl
  let μ (i : Fin a.q.N) := freeBridge (SFLean.Full.Contrib.SUPT.native a.q).geometry 1
    (kineticCoefficient 3 σ i*u) (fun _ => X i) (fun _ => Y i)
  let (i : Fin a.q.N) : IsFiniteMeasure (μ i) :=
    ⟨lt_top_iff_ne_top.mpr (SFLean.Full.W.F2SAN009.freeBridge_mass_ne_top _ _ _ _ _)⟩
  let S (τ : Assignment a.q.N (a.nstar+1)) : Set (Fin a.q.N → Path 1) :=
    {w | ∀ v : Time, (fun i =>
      canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (w i v 0)) ∈
      @colorAllowed R3 _ a.q.N (a.nstar+1) a.pathJob.geometry τ}
  let F (w : Fin a.q.N → Path 1) : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (u*timePotential W (SFLean.Full.W.F2SAN005.assemblePaths a.q.N w)))
  have he : {w : Fin a.q.N → Path 1 | (fun i => w (p i)) ∈ S (fun i => σ (p i))} = S σ := by
    ext w
    exact forall_congr' (fun v => @colorAllowed_relabel R3 _ a.q.N (a.nstar+1)
      a.pathJob.geometry σ p
      (fun i => canonical (SFLean.Full.Contrib.SUPT.native a.q).geometry (w i v 0)))
  have hi : (∫⁻ w in S (fun i => σ (p i)), F w ∂Measure.pi (fun i => μ (p i))) =
      ∫⁻ w in S σ, F w ∂Measure.pi μ := by
    rw [setLIntegral_pi_relabel μ p, he]
    apply lintegral_congr
    intro w
    exact congrArg (fun t => ENNReal.ofReal (Real.exp (u*t))) (timePotential_relabel _ W p w)
  exact congrArg₂ (fun (x : ℝ) (y : ℝ≥0∞) => ENNReal.ofReal (Real.exp (-u*x))*y) hgap hi

def assignmentIntegrand (a : Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar+1)) (X : Start a.q.N) : ℝ≥0∞ :=
  ∑ π : Equiv.Perm (Fin a.q.N),
    if (∀ i, σ (π i) = σ i) then
      mixedFieldKernel a W (beta (SFLean.Full.Contrib.SUPT.native a.q)) σ X (fun i => X (π i))
    else 0

def assignmentLoop (a : Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar+1)) : ℝ≥0∞ :=
  ∫⁻ X, assignmentIntegrand a W σ X
    ∂positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N

theorem positionLaw_relabel (a : Application) (p : Equiv.Perm (Fin a.q.N)) :
    MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin a.q.N => R3) p).symm
      (positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N)
      (positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N) := by
  let : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  let : SigmaFinite (SFLean.Full.W.PATH030.cubeLaw
      (SFLean.Full.Contrib.SUPT.length a.q)) := by
    unfold SFLean.Full.W.PATH030.cubeLaw
    infer_instance
  change MeasurePreserving _
    (SFLean.Full.Defs.Paths.startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q))
    (SFLean.Full.Defs.Paths.startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q))
  rw [SFLean.Full.W.PATH030.startLaw_pi]
  exact (measurePreserving_piCongrLeft
    (fun _ : Fin a.q.N => SFLean.Full.W.PATH030.cubeLaw
      (SFLean.Full.Contrib.SUPT.length a.q)) p).symm

theorem assignmentIntegrand_relabel (a : Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar+1)) (p : Equiv.Perm (Fin a.q.N)) (X : Start a.q.N) :
    assignmentIntegrand a W (fun i => σ (p i)) (fun i => X (p i)) =
      assignmentIntegrand a W σ X := by
  unfold assignmentIntegrand
  rw [← Equiv.sum_comp p.permCongr (fun π : Equiv.Perm (Fin a.q.N) =>
    if (∀ i, σ (π i) = σ i) then
      mixedFieldKernel a W (beta (SFLean.Full.Contrib.SUPT.native a.q)) σ X (fun i => X (π i))
    else 0)]
  apply Finset.sum_congr rfl
  intro π _
  have hp : (∀ i, σ (p (π i)) = σ (p i)) ↔
      (∀ i, σ (p.permCongr π i) = σ i) := by
    constructor
    · intro h i
      simpa only [Equiv.permCongr_apply, p.apply_symm_apply] using h (p.symm i)
    · intro h i
      simpa only [Equiv.permCongr_apply, p.symm_apply_apply] using h (p i)
  by_cases h : ∀ i, σ (p (π i)) = σ (p i)
  · rw [ite_eq_left h, ite_eq_left (hp.mp h)]
    simpa only [Equiv.permCongr_apply, p.symm_apply_apply] using
      mixedFieldKernel_relabel a W (beta (SFLean.Full.Contrib.SUPT.native a.q)) σ p X
        (fun i => X (p.permCongr π i))
  · rw [ite_eq_right h, ite_eq_right (fun ht => h (hp.mpr ht))]

theorem assignmentLoop_relabel (a : Application) (W : R3 → ℝ)
    (σ : Assignment a.q.N (a.nstar+1)) (p : Equiv.Perm (Fin a.q.N)) :
    assignmentLoop a W (fun i => σ (p i)) = assignmentLoop a W σ := by
  calc
    _ = ∫⁻ X, assignmentIntegrand a W (fun i => σ (p i)) (fun i => X (p i))
        ∂positionLaw (SFLean.Full.Contrib.SUPT.native a.q).geometry a.q.N :=
      ((positionLaw_relabel a p).lintegral_comp_emb
        (MeasurableEquiv.piCongrLeft (fun _ : Fin a.q.N => R3) p).symm.measurableEmbedding _).symm
    _ = _ := lintegral_congr (assignmentIntegrand_relabel a W σ p)

end SFLean.Full.W.AMM29
