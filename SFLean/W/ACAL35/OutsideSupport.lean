module

public import SFLean.W.ACAL35.Localization
public import SFLean.W.THX002.KernelPair

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL35
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem positionLaw_support_of_kernel {g : Geometry} {n : ℕ} (ρ : State g n)
    (hρ : spectralStateValid ρ) (B : Set (Config n)) (hB : MeasurableSet B)
    (hkernel : ∀ᵐ X ∂configLaw g n, ∀ᵐ Y ∂configLaw g n,
      X ∈ B → stateKernel ρ X Y = 0) :
    ∀ᵐ X ∂positionLaw ρ, X ∉ B := by
  have hsigma := SFLean.Full.W.THX002.configLaw_sigmaFinite g n
  have hprod : ∀ᵐ Z ∂(configLaw g n).prod (configLaw g n),
      Z.1 ∈ B → stateKernel ρ Z.1 Z.2 = 0 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr hkernel
    have h1 : MeasurableSet {Z : Config n × Config n | Z.1 ∈ B} := hB.preimage measurable_fst
    have h2 : MeasurableSet {Z : Config n × Config n | stateKernel ρ Z.1 Z.2 = 0} :=
      measurableSet_eq_fun (SFLean.Full.W.THX002.stateKernel_measurable ρ) measurable_const
    convert h1.compl.union h2 using 1
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
  have hvec (i : ℕ) (hi : 0 < ρ.weight i) :
      ∀ᵐ X ∂configLaw g n, X ∈ B → (ρ.vector i).1 X = 0 := by
    let v := (ρ.vector i).1
    have hmem : MemLp (B.indicator v) 2 (configLaw g n) := (Lp.memLp v).indicator hB
    let u := hmem.toLp (B.indicator v)
    have hu : u =ᵐ[configLaw g n] B.indicator v := hmem.coeFn_toLp
    have hpair : statePair ρ u v = 0 := by
      rw [SFLean.Full.W.THX002.statePair_kernel_integral hρ]
      apply integral_eq_zero_of_ae
      have hu' := (Measure.quasiMeasurePreserving_fst (μ:=configLaw g n)
        (ν:=configLaw g n)).ae_eq_comp hu
      filter_upwards [hprod, hu'] with Z hZ huZ
      change star (u Z.1) * stateKernel ρ Z.1 Z.2 * v Z.2 = 0
      dsimp only [Function.comp_apply] at huZ
      by_cases hZB : Z.1 ∈ B
      · rw [hZ hZB, mul_zero, zero_mul]
      · simp [huZ, Set.indicator_of_notMem hZB]
    have hinner : inner ℂ u v = inner ℂ u u := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu] with X hX
      by_cases hXB : X ∈ B <;> simp [hX, hXB]
    have hw : (ρ.weight i : ℂ)*inner ℂ u v = 0 := by
      rw [← SFLean.Full.W.THX002.stateOperator_pair hρ,
        SFLean.Full.W.THX002.stateOperator_eigenvector hρ hi, inner_smul_right] at hpair
      exact hpair
    have huv : inner ℂ u v = 0 :=
      (mul_eq_zero.mp hw).resolve_left (by exact_mod_cast hi.ne')
    have hu0 : u = 0 := inner_self_eq_zero.mp (hinner.symm.trans huv)
    have hueq : u =ᵐ[configLaw g n] (fun _ => 0) := by
      rw [hu0]
      exact Lp.coeFn_zero _ _ _
    filter_upwards [hu, hueq] with X hX hX0 hXB
    simpa only [Set.indicator_of_mem hXB] using hX.symm.trans hX0
  have hd : Measurable (fun X : Config n =>
      ∑' i, ENNReal.ofReal (ρ.weight i*‖(ρ.vector i).1 X‖^2)) := by
    apply Measurable.tsum
    intro i
    exact (measurable_const.mul ((Lp.stronglyMeasurable _).measurable.norm.pow_const 2)).ennreal_ofReal
  apply (ae_withDensity_iff hd).mpr
  have hall : ∀ᵐ X ∂configLaw g n, ∀ i, 0 < ρ.weight i → X ∈ B → (ρ.vector i).1 X = 0 :=
    ae_all_iff.mpr (fun i => by
      by_cases hi : 0 < ρ.weight i
      · exact (hvec i hi).mono (fun X hX _ => hX)
      · exact ae_of_all _ (fun _ h => (hi h).elim))
  filter_upwards [hall] with X hX hden hXB
  apply hden
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  by_cases hi : 0 < ρ.weight i
  · simp [hX i hi hXB]
  · have hw : ρ.weight i = 0 := le_antisymm (le_of_not_gt hi) (hρ.1 i)
    simp [hw]

theorem outside_factor_zero {g : Geometry} {J : ℕ} {O : Set Point} (m : Masks)
    (hm : masksValid g O m) (j : Fin (J+1)) (X : Config (J-j.val)) (Z : Config j.val)
    (i : Fin (J-j.val)) (hi : m.inside (X i) = 1) :
    sectorFactor m j.val (joinConfig (Nat.le_of_lt_succ j.isLt) Z X) = 0 := by
  have ho : m.outside (X i) = 0 := by
    have hh := hm.2.2.2.1 (X i)
    rw [hi] at hh
    nlinarith [sq_nonneg (m.outside (X i))]
  let q : Fin J := Fin.cast (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) (Fin.natAdd j.val i)
  have hq : ¬ q.val < j.val := by dsimp only [q]; simp
  have hXq : joinConfig (Nat.le_of_lt_succ j.isLt) Z X q = X i := by
    simp [joinConfig, q]
  unfold sectorFactor
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  rw [ite_eq_right hq, hXq, ho]

theorem OutsideSupportStatement_holds : SFLean.Full.Contrib.ACAL35.OutsideSupportStatement := by
  intro p _ J O m σ l A hm _ hl hv hmask j hj
  let B : Set (Config (J-j.val)) := {X | ∃ i, X i ∈ centralRegion p.geometry A (1/4)}
  have hB : MeasurableSet B := by
    have heq : B = ⋃ i, {X | X i ∈ centralRegion p.geometry A (1/4)} := by ext X; simp [B]
    rw [heq]
    exact MeasurableSet.iUnion (fun i => (centralRegion_open _ _ _).measurableSet.preimage
      (measurable_pi_apply i))
  have hρ : spectralStateValid (l.outside j) :=
    ⟨(hv.2.2 j hj).2.2.2.1.1, (hv.2.2 j hj).2.2.2.1.2.1,
      fun i hi => ((hv.2.2 j hj).2.2.2.1.2.2.1 i hi).2, (hv.2.2 j hj).2.2.2.1.2.2.2⟩
  have hk : ∀ᵐ X ∂configLaw p.geometry (J-j.val),
      ∀ᵐ Y ∂configLaw p.geometry (J-j.val), X ∈ B → stateKernel (l.outside j) X Y = 0 := by
    filter_upwards [(hl.2 j hj).2] with X hX
    filter_upwards [hX] with Y hXY hXB
    obtain ⟨i, hi⟩ := hXB
    rw [hXY.2]
    have hz : (fun Z => sectorKernel σ m j.val
        (joinConfig (Nat.le_of_lt_succ j.isLt) Z X)
        (joinConfig (Nat.le_of_lt_succ j.isLt) Z Y)) = fun _ => 0 := by
      funext Z
      simp [sectorKernel, outside_factor_zero m hm j X Z i (hmask (X i) hi)]
    rw [hz, integral_zero, zero_div]
  have hsupport := positionLaw_support_of_kernel (l.outside j) hρ B hB hk
  filter_upwards [hsupport] with X hX i hi
  exact hX ⟨i, hi⟩

end SFLean.Full.W.ACAL35
