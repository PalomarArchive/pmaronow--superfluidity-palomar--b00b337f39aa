module

public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import OAI.Analysis.HardSphere.Fourier.CharacterDerivativeFactor

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX022
open SFLean.Full.Operators
open SFLean.Full.Operators.Fix.Reuse

theorem torusAllowed_one (L : Length) (a : ℝ) : torusAllowed 1 L a = univ := by
  ext X
  simp [torusAllowed]

theorem one_domain_eq (L : Length) (a b : ℝ) :
    torusFormDomain 1 L a = torusFormDomain 1 L b := by
  simp only [torusFormDomain, torusSmoothJets, torusAllowed_one]

def modeJet (L : Length) (k : Direction 1 → ℤ) : TorusJet 1 L :=
  makeJet ((OPW007.scalarTransport 1 L).symm (OAI.HardSphere.characterL2 1 L k))
    (fun p => (OPW007.scalarTransport 1 L).symm
      (OAI.HardSphere.characterDerivativeFactor L (k p) • OAI.HardSphere.characterL2 1 L k))

theorem modeJet_donor (L : Length) (k : Direction 1 → ℤ) :
    OPW007.donorJet (modeJet L k) =
      (OAI.HardSphere.characterTest 1 L (-1) (by norm_num) k).jet := by
  rw [OAI.HardSphere.characterTest_jet]
  apply Prod.ext
  · simp [OPW007.donorJet, modeJet, scalar, makeJet]
  · funext p
    simp [OPW007.donorJet, modeJet, Operators.gradient, makeJet]

theorem modeJet_mem (L : Length) (a : ℝ) (k : Direction 1 → ℤ) :
    modeJet L k ∈ torusFormDomain 1 L a := by
  let t := OAI.HardSphere.characterTest 1 L (-1) (by norm_num) k
  have hf : MemLp t.toFun 2 (torusLaw 1 L) := by
    rw [OPW007.torusLaw_eq_donor]
    exact t.memLp
  have hg : ∀ p, MemLp (torusDerivative 1 L t.toFun p) 2 (torusLaw 1 L) := by
    intro p
    rw [OPW007.torusLaw_eq_donor]
    exact t.partial_memLp p
  let u := makeJet (hf.toLp t.toFun) (fun p => (hg p).toLp _)
  have hu : u ∈ torusSmoothJets 1 L a := by
    refine ⟨t.toFun, t.smooth, t.compact, ?_, ?_, hf, hg, rfl⟩
    · rw [torusAllowed_one]
      exact subset_univ _
    · intro σ X
      congr 1
      funext i
      exact congrArg X (Subsingleton.elim (σ i) i)
  have hdu : OPW007.donorJet u = t.jet := by
    apply Prod.ext
    · exact OPW007.l2MeasureEquiv_toLp (OPW007.torusLaw_eq_donor 1 L) hf t.memLp
    · funext p
      exact OPW007.l2MeasureEquiv_toLp (OPW007.torusLaw_eq_donor 1 L)
        (hg p) (t.partial_memLp p)
  have he : modeJet L k = u :=
    OPW007.donorJet_injective 1 L ((modeJet_donor L k).trans hdu.symm)
  rw [he]
  exact subset_closure hu

theorem circle_fourier_inner (L : Length) (i j : ℤ) :
    (∫ z : AddCircle L.val, fourier j z * starRingEnd ℂ (fourier i z)
      ∂(MeasureSpace.volume : Measure (AddCircle L.val))) =
        if i = j then (L.val : ℂ) else 0 := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  have h := orthonormal_iff_ite.mp (orthonormal_fourier (T := L.val)) i j
  rw [ContinuousMap.inner_toLp] at h
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure]
  rw [h, ENNReal.toReal_ofReal L.property.le]
  split_ifs <;> simp_all

theorem character_inner (L : Length) (k l : Direction 1 → ℤ) :
    inner ℂ (OAI.HardSphere.characterL2 1 L k) (OAI.HardSphere.characterL2 1 L l) =
      if k = l then (L.val ^ 3 : ℂ) else 0 := by
  classical
  change inner ℂ (ContinuousMap.toLp 2 (MeasureSpace.volume : Measure (Configuration 1 L)) ℂ _)
    (ContinuousMap.toLp 2 (MeasureSpace.volume : Measure (Configuration 1 L)) ℂ _) = _
  rw [ContinuousMap.inner_toLp]
  simp only [OAI.HardSphere.configurationCharacter, ContinuousMap.coe_mk, map_prod,
    ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : Torus L) =>
    ∏ c, fourier (l (i, c)) (x c) * starRingEnd ℂ (fourier (k (i, c)) (x c)))]
  have hi (i : Fin 1) := integral_fintype_prod_volume_eq_prod
    (fun c (z : AddCircle L.val) =>
      fourier (l (i, c)) z * starRingEnd ℂ (fourier (k (i, c)) z))
  simp_rw [hi, circle_fourier_inner]
  by_cases h : k = l
  · subst l
    simp
  · rw [ite_eq_right h]
    obtain ⟨p, hp⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ p.1)
    apply Finset.prod_eq_zero (Finset.mem_univ p.2)
    simp [hp]

theorem modeJet_pair (L : Length) (a : ℝ) (k : Direction 1 → ℤ)
    (v : TorusJet 1 L) (hv : v ∈ torusFormDomain 1 L a) :
    kineticPair v (modeJet L k) = (OAI.HardSphere.fourierEnergy 1 L k : ℂ) *
      inner ℂ (scalar v) (scalar (modeJet L k)) := by
  have hv' : v ∈ torusFormDomain 1 L (-1) := by
    rwa [one_domain_eq L a (-1)] at hv
  have h := OAI.HardSphere.character_form_pairing 1 L (-1) (by norm_num) k
    (OPW007.donorJet_mem_dirichlet hv')
  rw [← modeJet_donor L k] at h
  simp only [OAI.HardSphere.Variational.gradientPairing, OPW007.donorJet,
    LinearIsometryEquiv.inner_map_map] at h
  change kineticPair (modeJet L k) v = _ at h
  have hm : OAI.HardSphere.characterL2 1 L k =
      OPW007.scalarTransport 1 L (scalar (modeJet L k)) := by
    simp [modeJet, scalar, makeJet]
  rw [hm, LinearIsometryEquiv.inner_map_map] at h
  rw [(kineticPairLaws univ).2.1 v (mem_univ _) (modeJet L k) (mem_univ _), h]
  simp [star_mul, inner_conj_symm, mul_comm]

def normalizedJet (L : Length) (k : Direction 1 → ℤ) : TorusJet 1 L :=
  ((Real.sqrt (L.val ^ 3))⁻¹ : ℂ) • modeJet L k

theorem normalizedJet_mem (L : Length) (a : ℝ) (k : Direction 1 → ℤ) :
    normalizedJet L k ∈ torusFormDomain 1 L a := by
  obtain ⟨Q, hQ⟩ := OPW005.TorusTestLinearityStatement_holds 1 L a
  have hD : (Q.topologicalClosure : Set _) = torusFormDomain 1 L a := congrArg closure hQ
  have hm : modeJet L k ∈ Q.topologicalClosure := by
    change modeJet L k ∈ (Q.topologicalClosure : Set _)
    rw [hD]
    exact modeJet_mem L a k
  change _ • modeJet L k ∈ torusFormDomain 1 L a
  rw [← hD]
  exact Q.topologicalClosure.smul_mem _ hm

theorem normalizedJet_orthonormal (L : Length) :
    Orthonormal ℂ (fun k => scalar (normalizedJet L k)) := by
  classical
  rw [orthonormal_iff_ite]
  intro k l
  change inner ℂ
    (((Real.sqrt (L.val ^ 3))⁻¹ : ℂ) •
      (OPW007.scalarTransport 1 L).symm (OAI.HardSphere.characterL2 1 L k))
    (((Real.sqrt (L.val ^ 3))⁻¹ : ℂ) •
      (OPW007.scalarTransport 1 L).symm (OAI.HardSphere.characterL2 1 L l)) = _
  rw [inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map, character_inner]
  have hL := L.property
  have hs : Real.sqrt (L.val ^ 3) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hsC : (Real.sqrt (L.val ^ 3) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hsq : (Real.sqrt (L.val ^ 3) : ℂ) ^ 2 = (L.val ^ 3 : ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ L.val ^ 3 by positivity)
  split_ifs
  · simp only [map_inv₀, Complex.conj_ofReal]
    rw [← hsq]
    field_simp
  · simp

theorem normalizedJet_pair (L : Length) (a : ℝ) (k : Direction 1 → ℤ)
    (v : TorusJet 1 L) (hv : v ∈ torusFormDomain 1 L a) :
    kineticPair v (normalizedJet L k) = (OAI.HardSphere.fourierEnergy 1 L k : ℂ) *
      inner ℂ (scalar v) (scalar (normalizedJet L k)) := by
  let c : ℂ := (Real.sqrt (L.val ^ 3))⁻¹
  change kineticPair v (c • modeJet L k) = (OAI.HardSphere.fourierEnergy 1 L k : ℂ) *
    inner ℂ (scalar v) (c • scalar (modeJet L k))
  rw [(kineticPairLaws (torusFormDomain 1 L a)).2.2.2 c v hv
    (modeJet L k) (modeJet_mem L a k), modeJet_pair L a k v hv, inner_smul_right]
  ring

theorem normalizedJet_dense (L : Length) :
    (Submodule.span ℂ (range (fun k => scalar (normalizedJet L k)))).topologicalClosure = ⊤ := by
  let T := (OPW007.scalarTransport 1 L).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hT : DenseRange T := (OPW007.scalarTransport 1 L).symm.surjective.denseRange
  have hd := hT.topologicalClosure_map_submodule (OAI.HardSphere.characterL2_span_dense 1 L)
  have hraw : (Submodule.span ℂ (range (fun k => scalar (modeJet L k)))).topologicalClosure = ⊤ := by
    change (Submodule.span ℂ (range
      ((OPW007.scalarTransport 1 L).symm ∘ OAI.HardSphere.characterL2 1 L))).topologicalClosure = ⊤
    rw [range_comp]
    rw [Submodule.map_span] at hd
    exact hd
  have hc : ((Real.sqrt (L.val ^ 3))⁻¹ : ℂ) ≠ 0 := by
    apply inv_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (pow_pos L.property 3)))
  have hs : Submodule.span ℂ (range (fun k => scalar (normalizedJet L k))) =
      Submodule.span ℂ (range (fun k => scalar (modeJet L k))) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      have hm := Submodule.smul_mem
        (Submodule.span ℂ (range (fun k => scalar (normalizedJet L k))))
        (((Real.sqrt (L.val ^ 3))⁻¹ : ℂ)⁻¹)
        (Submodule.subset_span (mem_range_self k))
      change (((Real.sqrt (L.val ^ 3))⁻¹ : ℂ)⁻¹) •
        (((Real.sqrt (L.val ^ 3))⁻¹ : ℂ) • scalar (modeJet L k)) ∈ _ at hm
      rw [inv_smul_smul₀ hc] at hm
      exact hm
  rw [hs]
  exact hraw

end SFLean.Full.W.NIX022
