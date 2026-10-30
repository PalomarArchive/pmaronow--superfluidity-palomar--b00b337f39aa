module

public import SFLean.W.ARM16.Projection
public import SFLean.W.NIX033.TorusMeasure

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM16

open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW036

def singleCutoff {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (i : Fin j)
    (Y : Config (j+1)) : ℝ := insertionCutoff r (distance (.torus L) (Y 0) (Y i.succ))

def euclideanSingle {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ) (i : Fin j)
    (Y : SFLean.Full.Operators.Ambient (j+1)) : ℝ :=
  insertionCutoff r (OAI.HardSphere.torusDistance L
    (SFLean.Full.W.NIX033.euclideanProject (j+1) L Y 0)
    (SFLean.Full.W.NIX033.euclideanProject (j+1) L Y i.succ))

theorem euclideanSingle_lipschitz {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (i : Fin j) :
    LipschitzWith ⟨Real.sqrt 2/(9*r/10), by positivity⟩ (euclideanSingle L r i) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  have h := ((insertionCutoff_lipschitz hr).comp
    (SFLean.Full.W.NIX033.distance_pair_euclidean_lipschitz j L i)).dist_le_mul X Y
  change dist (euclideanSingle L r i X) (euclideanSingle L r i Y) ≤
    ((‖(9*r/10)⁻¹‖₊ : ℝ)*Real.sqrt 2)*dist X Y at h
  rw [coe_nnnorm, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (by positivity : 0 < 9*r/10))] at h
  change dist (euclideanSingle L r i X) (euclideanSingle L r i Y) ≤
    (Real.sqrt 2/(9*r/10))*dist X Y
  convert h using 1
  ring

theorem singleCutoff_lipschitz {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (i : Fin j) :
    ∃ K : ℝ≥0, LipschitzWith K (singleCutoff L r i) := by
  have h := (euclideanSingle_lipschitz L hr i).comp
    (SFLean.Full.W.NIX033.flatten (j+1)).toContinuousLinearMap.lipschitzWith
  exact ⟨_, h⟩

theorem singleCutoff_gradient_bound {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (i : Fin j) (Y : Config (j+1)) :
    (∑ p : Direction (j+1), realDirection (singleCutoff L r i) p Y ^2) ≤ 4/r^2 := by
  have hdir (p : Direction (j+1)) : realDirection (singleCutoff L r i) p Y =
      fderiv ℝ (euclideanSingle L r i) (SFLean.Full.W.NIX033.flatten (j+1) Y)
        (EuclideanSpace.basisFun (Direction (j+1)) ℝ p) := by
    unfold realDirection
    change fderiv ℝ (euclideanSingle L r i ∘ SFLean.Full.W.NIX033.flatten (j+1)) Y _ = _
    rw [(SFLean.Full.W.NIX033.flatten (j+1)).comp_right_fderiv]
    change fderiv ℝ (euclideanSingle L r i) _
      (SFLean.Full.W.NIX033.flatten (j+1) (Pi.single p.1 (Pi.single p.2 1))) = _
    rw [SFLean.Full.W.NIX033.flatten_single]
  simp_rw [hdir]
  rw [← (EuclideanSpace.basisFun (Direction (j+1)) ℝ).norm_dual]
  have hn := norm_fderiv_le_of_lipschitz ℝ
    (x₀ := SFLean.Full.W.NIX033.flatten (j+1) Y) (euclideanSingle_lipschitz L hr i)
  have hsq := (sq_le_sq₀ (norm_nonneg _)
    (show 0 ≤ Real.sqrt 2/(9*r/10) by positivity)).mpr hn
  apply hsq.trans
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  apply (div_le_div_iff₀ (sq_pos_of_pos (by positivity : 0 < 9*r/10)) (sq_pos_of_pos hr)).2
  nlinarith [sq_pos_of_pos hr]

theorem singleCutoff_gradient_far {j : ℕ} (L : OAI.HardSphere.Length)
    {r : ℝ} (hr : 0 < r) (i : Fin j) (Y : Config (j+1))
    (hfar : 2*r ≤ distance (.torus L) (Y 0) (Y i.succ)) :
    fderiv ℝ (singleCutoff L r i) Y = 0 := by
  have hone : singleCutoff L r i Y = 1 := insertionCutoff_eq_one hr hfar
  apply IsLocalMax.fderiv_eq_zero
  apply Eventually.of_forall
  intro Z
  rw [hone]
  exact insertionCutoff_le_one _ _

theorem minimum_attained {j : ℕ} (L : OAI.HardSphere.Length) (r : ℝ)
    (Y : Config (j+1)) :
    (SFLean.Full.W.THW036.minimumCutoff (.torus L) r (Fin.tail Y) (Y 0) = 1) ∨
      ∃ i : Fin j, SFLean.Full.W.THW036.minimumCutoff (.torus L) r (Fin.tail Y) (Y 0) =
        singleCutoff L r i Y := by
  let f : Option (Fin j) → ℝ := fun i => i.elim 1 (fun i => singleCutoff L r i Y)
  have he : minimumCutoff (.torus L) r (Fin.tail Y) (Y 0) = sInf (range f) := by
    rw [minimumCutoff_eq_inf', Finset.inf'_eq_csInf_image]
    simp only [Finset.coe_univ, Set.image_univ]
    rfl
  obtain ⟨i, hi⟩ := SFLean.Full.W.NIX032.finite_minimum_attained f
  rw [he]
  cases i with
  | none => exact Or.inl hi.symm
  | some i => exact Or.inr ⟨i, hi.symm⟩

theorem fderiv_eq_of_contact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hle : ∀ y, u y ≤ v y) (he : u x = v x) : fderiv ℝ u x = fderiv ℝ v x := by
  have hm : IsLocalMin (v-u) x := Eventually.of_forall (fun y => by
    change v x-u x ≤ v y-u y
    rw [he, sub_self]
    exact sub_nonneg.mpr (hle y))
  have hz := hm.fderiv_eq_zero
  rw [fderiv_sub hv hu] at hz
  exact (sub_eq_zero.mp hz).symm

end SFLean.Full.W.ARM16
