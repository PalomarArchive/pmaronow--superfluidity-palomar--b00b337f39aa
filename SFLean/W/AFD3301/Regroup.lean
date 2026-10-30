module

public import SFLean.W.AFD3301.StateField
public import SFLean.Full.Contrib.AFD3301.InsideLaw

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD3301
open SFLean.Full.Thermal.Energy

def joinEquiv {i J : ℕ} (hi : i ≤ J) : (Config i × Config (J-i)) ≃ᵐ Config J :=
  (Fin.appendHomeomorph (X := Point) i (J-i)).toMeasurableEquiv.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin J => Point) (finCongr (Nat.add_sub_of_le hi)))

theorem joinEquiv_apply {i J : ℕ} (hi : i ≤ J) (X : Config i) (Z : Config (J-i)) :
    joinEquiv hi (X,Z) = joinConfig hi X Z := rfl

def regroupEquiv {i J : ℕ} (hi : i ≤ J) :
    (Config i × (ℕ × Config (J-i))) ≃ᵐ (Config J × ℕ) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Config i)) MeasurableEquiv.prodComm).trans
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodCongr (joinEquiv hi) (MeasurableEquiv.refl ℕ)))

theorem regroupEquiv_apply {i J : ℕ} (hi : i ≤ J)
    (z : Config i × (ℕ × Config (J-i))) :
    regroupEquiv hi z = (joinConfig hi z.1 z.2.2, z.2.1) := rfl

theorem regroup_measurePreserving (g : Geometry) {i J : ℕ} (hi : i ≤ J) :
    MeasurePreserving (regroupEquiv hi)
      ((configLaw g i).prod (Measure.count.prod (configLaw g (J-i))))
      ((configLaw g J).prod Measure.count) := by
  have := THX002.configLaw_sigmaFinite g i
  have := THX002.configLaw_sigmaFinite g (J-i)
  have ha := (measurePreserving_prodAssoc (configLaw g i) (configLaw g (J-i))
    (Measure.count : Measure ℕ)).symm MeasurableEquiv.prodAssoc
  have hb := (MeasurePreserving.id (configLaw g i)).prod
    (Measure.measurePreserving_swap (μ := (Measure.count : Measure ℕ)) (ν := configLaw g (J-i)))
  have hc := (THW008.joinConfig_measurePreserving g hi).prod
    (MeasurePreserving.id (Measure.count : Measure ℕ))
  exact hc.comp (ha.comp hb)

def regroupField {i J : ℕ} (hi : i ≤ J) (ψ : Config J × ℕ → ℂ)
    (z : Config i × (ℕ × Config (J-i))) : ℂ := ψ (regroupEquiv hi z)

theorem regroupField_measurable {i J : ℕ} (hi : i ≤ J) {ψ : Config J × ℕ → ℂ}
    (hψ : StronglyMeasurable ψ) : StronglyMeasurable (regroupField hi ψ) :=
  hψ.comp_measurable (regroupEquiv hi).measurable

theorem regroupField_memLp {g : Geometry} {i J : ℕ} (hi : i ≤ J) {ψ : Config J × ℕ → ℂ}
    (h₂ : MemLp ψ 2 ((configLaw g J).prod Measure.count)) :
    MemLp (regroupField hi ψ) 2
      ((configLaw g i).prod (Measure.count.prod (configLaw g (J-i)))) :=
  h₂.comp_measurePreserving (regroup_measurePreserving g hi)

theorem initialConfig_join {J : ℕ} (j : Fin (J+1))
    (X : Config j.val) (Z : Config (J-j.val)) :
    Contrib.AFD3301.initialConfig j (joinConfig (Nat.le_of_lt_succ j.isLt) X Z) = X := by
  funext a
  change Fin.append X Z (Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)).symm
    (Fin.castLE (Nat.le_of_lt_succ j.isLt) a)) = X a
  rw [show Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)).symm
    (Fin.castLE (Nat.le_of_lt_succ j.isLt) a) = Fin.castAdd (J-j.val) a from Fin.ext rfl]
  exact Fin.append_left X Z a

theorem initialConfig_measurable {J : ℕ} (j : Fin (J+1)) :
    Measurable (Contrib.AFD3301.initialConfig j) := by
  exact measurable_pi_iff.mpr (fun a => measurable_pi_apply _)

theorem regroupStateField_kernel {g : Geometry} {i J : ℕ} (hi : i ≤ J)
    {σ : State g J} (hσ : spectralStateValid σ) {c : ℝ} (hc : 0 ≤ c)
    {b : Config J → ℝ} (hb : Measurable b) (hb₁ : ∀ X, b X ^ 2 ≤ 1) :
    ∀ᵐ X ∂configLaw g i, ∀ᵐ Y ∂configLaw g i,
      fieldKernel (ν := Measure.count.prod (configLaw g (J-i)))
        (regroupField hi (stateField σ c b)) (X,Y) =
      ∫ Z, (c : ℂ) * (b (joinConfig hi X Z) : ℂ) *
        stateKernel σ (joinConfig hi X Z) (joinConfig hi Y Z) *
        (b (joinConfig hi Y Z) : ℂ) ∂configLaw g (J-i) := by
  have := THX002.configLaw_sigmaFinite g i
  have := THX002.configLaw_sigmaFinite g (J-i)
  have hm := regroupField_measurable hi (stateField_measurable σ c hb)
  have h₂ := regroupField_memLp hi (stateField_memLp hσ hc hb hb₁)
  have hr := field_rows_memLp hm h₂
  filter_upwards [hr] with X hX
  filter_upwards [hr] with Y hY
  have hint : Integrable (fun z => regroupField hi (stateField σ c b) (X,z) *
      star (regroupField hi (stateField σ c b) (Y,z)))
      (Measure.count.prod (configLaw g (J-i))) :=
    memLp_one_iff_integrable.mp (hX.mul hY.star)
  unfold fieldKernel
  rw [integral_prod_symm _ hint]
  apply integral_congr_ae
  filter_upwards [hint.prod_left_ae] with Z hZ
  rw [integral_countable hZ]
  simp only [count_real_singleton, one_smul, regroupField, regroupEquiv_apply]
  exact stateField_pair_tsum hσ.1 hc b _ _

theorem regroupStateField_test_integral {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {σ : State g J} (hσ : stateValid r O σ) (j : Fin (J+1)) {c : ℝ} (hc : 0 ≤ c)
    {b : Config J → ℝ} (hb : Measurable b) (hb₁ : ∀ X, b X ^ 2 ≤ 1)
    {f : Config j.val → ℝ} {C : ℝ} (hf : Measurable f)
    (hf₁ : ∀ X, 0 ≤ f X ∧ f X ≤ C) :
    (∫ z, f z.1 * ‖regroupField (Nat.le_of_lt_succ j.isLt) (stateField σ c b) z‖ ^ 2
      ∂(configLaw g j.val).prod (Measure.count.prod (configLaw g (J-j.val)))) =
      c * expect σ (fun X => b X ^ 2 * f (Contrib.AFD3301.initialConfig j X)) := by
  let G : Config J × ℕ → ℝ := fun z =>
    f (Contrib.AFD3301.initialConfig j z.1) * ‖stateField σ c b z‖ ^ 2
  calc
    _ = ∫ z, G (regroupEquiv (Nat.le_of_lt_succ j.isLt) z)
        ∂(configLaw g j.val).prod (Measure.count.prod (configLaw g (J-j.val))) := by
      apply integral_congr_ae
      apply ae_of_all
      intro z
      simp only [G, regroupField, regroupEquiv_apply, initialConfig_join]
    _ = ∫ z, G z ∂(configLaw g J).prod Measure.count :=
      (regroup_measurePreserving g (Nat.le_of_lt_succ j.isLt)).integral_comp
        (regroupEquiv (Nat.le_of_lt_succ j.isLt)).measurableEmbedding G
    _ = _ := stateField_test_integral hσ hc hb hb₁
      (hf.comp (initialConfig_measurable j)) (fun X => hf₁ _)

end SFLean.Full.W.AFD3301
