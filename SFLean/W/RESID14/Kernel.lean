module

public import SFLean.Full.Contrib.RESID14.Coordinates
public import SFLean.W.RESID14.Sandwich
public import SFLean.W.THW071.ColorSectorIsometry
public import SFLean.W.THW008.Coordinates
public import SFLean.W.ACAL36.Kernel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID14
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD29 SFLean.Full.Contrib.RESID14

theorem colorSectorMap_adjoint {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (j : Fin (J+1)) :
    (THW071.colorSectorMap hm j).adjoint = THW071.colorSectorMap hm j := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [THW071.colorSectorMap_coe hm j u,
    THW071.colorSectorMap_coe hm j v] with X hu hv
  rw [hu, hv]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

def joinHomeomorph {J : ℕ} (j : Fin (J+1)) : ColorConfig J j ≃ₜ Config J :=
  (Fin.appendHomeomorph (X := Point) j.val (J-j.val)).trans
    (Homeomorph.piCongrLeft (Y := fun _ : Fin J => Point)
      (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))))

theorem joinHomeomorph_apply {J : ℕ} (j : Fin (J+1)) (X : ColorConfig J j) :
    joinHomeomorph j X = joinConfig (Nat.le_of_lt_succ j.isLt) X.1 X.2 := rfl

theorem stateKernel_pair_integrable {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (u v : Scalar g J) :
    Integrable (fun Z : Config J × Config J =>
      star (u Z.1) * stateKernel σ Z.1 Z.2 * v Z.2)
      ((configLaw g J).prod (configLaw g J)) := by
  have hm (k : ℕ) : Measurable (THX002.kernelPairTerm σ u v k) := by
    unfold THX002.kernelPairTerm
    fun_prop
  simpa only [THX002.kernelPairTerm_tsum] using ACAL36.integrable_series _ _ hm
    (THX002.kernelPairTerm_integrable σ u v) (THX002.kernelPairTerm_norm_summable hσ u v)

def productSectorMap {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (c : ProductCoordinates g J) (j : Fin (J+1)) :
    Scalar g J →L[ℂ] Entropy.Hilbert (ℕ × ℕ) :=
  (c.product j).toContinuousLinearMap ∘L THW071.colorSectorMap hm j

theorem productSectorMap_adjoint_frame {g : Geometry} {J : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {c : ProductCoordinates g J}
    (hc : ProductFrameRelation c) (j : Fin (J+1)) (a : ℕ × ℕ) :
    ∀ᵐ X ∂colorConfigLaw g J j,
      (productSectorMap hm c j).adjoint (Entropy.coordinateBasis _ a)
        (joinHomeomorph j X) =
      (Real.sqrt (Nat.choose J j.val) : ℂ) *
        (sectorFactor m j.val (joinHomeomorph j X) : ℂ) *
        (coordinateFrame (c.inside j) a.1 X.1 *
          coordinateFrame (c.outside j) a.2 X.2) := by
  simp only [productSectorMap, ContinuousLinearMap.adjoint_comp, colorSectorMap_adjoint,
    ContinuousLinearMap.comp_apply]
  have hV := (THW008.joinConfig_measurePreserving g
    (Nat.le_of_lt_succ j.isLt)).quasiMeasurePreserving.ae
    (THW071.colorSectorMap_coe hm j
      ((c.product j).toContinuousLinearMap.adjoint (Entropy.coordinateBasis _ a)))
  filter_upwards [hV, hc j a] with X hX hframe
  change _ = _ at hX
  rw [show joinHomeomorph j X = joinConfig (Nat.le_of_lt_succ j.isLt) X.1 X.2 from rfl]
  rw [hX, hframe]

theorem productSector_kernel {g : Geometry} {J : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {c : ProductCoordinates g J} (hc : ProductFrameRelation c)
    {σ : State g J} (hσ : spectralStateValid σ) (j : Fin (J+1))
    (d : ColorCoordinates g J) (hi : d.insideImage = c.inside)
    (ho : d.outsideImage = c.outside) (a b : ℕ × ℕ) :
    Integrable (jointKernelIntegrand σ m d j a b)
      ((colorConfigLaw g J j).prod (colorConfigLaw g J j)) ∧
    inner ℂ (Entropy.coordinateBasis _ a)
      (sandwich (productSectorMap hm c j) σ (Entropy.coordinateBasis _ b)) =
      ∫ Z, jointKernelIntegrand σ m d j a b Z
        ∂(colorConfigLaw g J j).prod (colorConfigLaw g J j) := by
  let := THW008.configLaw_sigmaFinite g j.val
  let := THW008.configLaw_sigmaFinite g (J-j.val)
  let := THW008.configLaw_sigmaFinite g J
  let : SigmaFinite (colorConfigLaw g J j) := by
    dsimp [colorConfigLaw]
    infer_instance
  let B := productSectorMap hm c j
  let u := B.adjoint (Entropy.coordinateBasis _ a)
  let v := B.adjoint (Entropy.coordinateBasis _ b)
  let f : Config J × Config J → ℂ := fun Z =>
    star (u Z.1) * stateKernel σ Z.1 Z.2 * v Z.2
  let F : ColorConfig J j × ColorConfig J j → Config J × Config J :=
    Prod.map (joinHomeomorph j) (joinHomeomorph j)
  have hF : MeasurePreserving F
      ((colorConfigLaw g J j).prod (colorConfigLaw g J j))
      ((configLaw g J).prod (configLaw g J)) :=
    (THW008.joinConfig_measurePreserving g (Nat.le_of_lt_succ j.isLt)).prod
      (THW008.joinConfig_measurePreserving g (Nat.le_of_lt_succ j.isLt))
  have he : (f ∘ F) =ᵐ[(colorConfigLaw g J j).prod (colorConfigLaw g J j)]
      jointKernelIntegrand σ m d j a b := by
    have ha := productSectorMap_adjoint_frame hm hc j a
    have hb := productSectorMap_adjoint_frame hm hc j b
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha,
      Measure.quasiMeasurePreserving_snd.ae hb] with Z hZa hZb
    dsimp [f, F, Function.comp_def, u, v, B] at *
    rw [hZa, hZb]
    simp only [jointKernelIntegrand, productFrame, hi, ho, sectorKernel,
      joinHomeomorph_apply, star_mul, map_mul, Complex.conj_ofReal, starRingEnd_apply]
    have hr (t : ℝ) : star (t : ℂ) = (t : ℂ) := by simp
    simp only [hr]
    have hs : (Real.sqrt (Nat.choose J j.val) : ℂ) ^ 2 = (Nat.choose J j.val : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg (Nat.choose J j.val))
    linear_combination
      (sectorFactor m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) Z.1.1 Z.1.2) : ℂ) *
      (sectorFactor m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) Z.2.1 Z.2.2) : ℂ) *
      star (coordinateFrame (c.inside j) a.1 Z.1.1) *
      star (coordinateFrame (c.outside j) a.2 Z.1.2) *
      stateKernel σ (joinConfig (Nat.le_of_lt_succ j.isLt) Z.1.1 Z.1.2)
        (joinConfig (Nat.le_of_lt_succ j.isLt) Z.2.1 Z.2.2) *
      (coordinateFrame (c.inside j) b.1 Z.2.1 *
        coordinateFrame (c.outside j) b.2 Z.2.2) * hs
  refine ⟨(hF.integrable_comp_of_integrable (stateKernel_pair_integrable hσ u v)).congr he, ?_⟩
  change inner ℂ _ (B (THX002.stateOperator σ (B.adjoint _))) = _
  rw [← ContinuousLinearMap.adjoint_inner_left, THX002.stateOperator_pair hσ,
    THX002.statePair_kernel_integral hσ]
  change (∫ Z, f Z ∂(configLaw g J).prod (configLaw g J)) = _
  rw [← hF.integral_comp ((joinHomeomorph j).measurableEmbedding.prodMap
    (joinHomeomorph j).measurableEmbedding) f]
  exact integral_congr_ae he

end SFLean.Full.W.RESID14
