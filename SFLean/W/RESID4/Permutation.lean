module

public import SFLean.W.RESID4.NativeAdapters
public import SFLean.W.RESID325.Symmetry
public import SFLean.W.SDX036.Spectral
public import SFLean.Full.Contrib.CC01.HalfTrace.Parseval

@[expose] public section

noncomputable section
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped Topology

namespace SFLean.Full.W.RESID4

open SFLean.Full.Thermal.Sandwich

/-- A unitary preserving spectral energy blocks commutes with heat pairings. -/
theorem heat_pairing_unitary {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : Hamiltonian H ℕ) (hK : HeatRegular K) (U : H ≃ₗᵢ[ℂ] H)
    (hc : ∀ i j, K.energy j ≠ K.energy i → inner ℂ (K.basis j) (U (K.basis i)) = 0)
    (t : ℝ) (ht : 0 < t) (u w : H) :
    (∑' k, (Real.exp (-t*K.energy k) : ℂ) *
      inner ℂ (U u) (K.basis k) * inner ℂ (K.basis k) (U w)) =
      ∑' k, (Real.exp (-t*K.energy k) : ℂ) *
        inner ℂ u (K.basis k) * inner ℂ (K.basis k) w := by
  have hp (x y : H) :
      (∑' k, (Real.exp (-t*K.energy k) : ℂ) *
        inner ℂ x (K.basis k) * inner ℂ (K.basis k) y) = inner ℂ x (heat K t y) := by
    have hh := (SDX036.heat_hasSum K hK t ht y).mapL (innerSL ℂ x)
    simpa only [inner_smul_right, innerSL_apply_apply, mul_comm, mul_left_comm,
      mul_assoc] using hh.tsum_eq
  have he := congrArg (fun A : H →L[ℂ] H => A w)
    (SDX036.heat_intertwining K K hK hK U.toContinuousLinearEquiv.toContinuousLinearMap
      hc t ht)
  change U (heat K t w) = heat K t (U w) at he
  rw [hp, hp, ← he, U.inner_map_map]

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID4

 theorem labelledCarrier_permutation (g : Geometry) (r : ℝ) (j : ℕ)
    (π : Equiv.Perm (Fin j)) {f : Scalar g j}
    (hf : f ∈ scalarCarrier g r j false) :
    THW079.permutationCLM g π f ∈ scalarCarrier g r j false := by
  apply closure_minimal (s := Prod.fst '' Thermal.Energy.formDomain g r j univ false)
    (t := {f | THW079.permutationCLM g π f ∈ scalarCarrier g r j false}) ?_ ?_ hf
  · rintro _ ⟨u, hu, rfl⟩
    exact subset_closure ⟨ACAL28.permutationJet g π u,
      ACAL28.permutationJet_domain g r j π hu, rfl⟩
  · exact isClosed_closure.preimage (THW079.permutationCLM g π).continuous

 theorem LabelledSpectralPermutationStatement_of_ContainerHeatTraceStatement
    (htrace : ContainerHeatTraceStatement) :
    SFLean.Full.Contrib.RESID327.LabelledSpectralPermutationStatement := by
  classical
  intro g hg r j W hr hj hW a v hf t ht π u w
  let S := (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨b, hb⟩ := Contrib.CC01.HalfTrace.carrier_basis S _ hf.2.2.1 rfl
  have hS : (S : Set (Scalar g j)) = scalarCarrier g r j false := hf.2.2.2.1
  have hmem (τ : Equiv.Perm (Fin j)) (f : S) : THW079.permutationCLM g τ f.val ∈ S := by
    change THW079.permutationCLM g τ f.val ∈ (S : Set (Scalar g j))
    rw [hS]
    exact labelledCarrier_permutation g r j τ (by rw [← hS]; exact f.property)
  have hcancel (τ : Equiv.Perm (Fin j)) (x : Scalar g j) :
      THW079.permutationCLM g τ⁻¹ (THW079.permutationCLM g τ x) = x := by
    rw [THW079.permutationCLM_comp]
    simp only [inv_mul_cancel]
    apply Lp.ext
    filter_upwards [THW079.coe_permutationCLM g 1 x] with X hX
    exact hX.trans (congrArg x (by ext i; rfl))
  let U : S ≃ₗᵢ[ℂ] S :=
    { toLinearEquiv :=
        { toFun := fun f => ⟨THW079.permutationCLM g π f.val, hmem π f⟩
          invFun := fun f => ⟨THW079.permutationCLM g π⁻¹ f.val, hmem π⁻¹ f⟩
          left_inv := fun f => Subtype.ext (hcancel π f.val)
          right_inv := fun f => Subtype.ext (by simpa only [inv_inv] using hcancel π⁻¹ f.val)
          map_add' := fun f h => Subtype.ext (map_add _ _ _)
          map_smul' := fun c f => Subtype.ext (map_smul _ _ _) }
      norm_map' := fun f => THW079.norm_permutationCLM g π f.val }
  let K : Hamiltonian S ℕ := ⟨b, a⟩
  have hK : HeatRegular K :=
    ⟨⟨a 0, fun k => hf.1 (Nat.zero_le k)⟩,
      fun s hs => LabelledHeatTraceSummabilityStatement_of_ContainerHeatTraceStatement
        htrace g hg r j W hr hj hW a v hf s hs⟩
  have heig (i : ℕ) : ∀ z ∈ Thermal.Energy.formDomain g r j univ false,
      Thermal.Energy.formPair W z (ACAL28.permutationJet g π (v i)) =
        (a i : ℂ) * inner ℂ z.1 (THW079.permutationCLM g π (v i).1) := by
    intro z hz
    have he := (hf.2.2.2.2 i).2 (ACAL28.permutationJet g π⁻¹ z)
      (ACAL28.permutationJet_domain g r j π⁻¹ hz)
    have hback : ACAL28.permutationJet g π (ACAL28.permutationJet g π⁻¹ z) = z := by
      rw [ACAL28.permutationJet_comp, mul_inv_cancel]
      apply ACAL28.form_jet_ext
        (ACAL28.permutationJet_domain g r j 1 hz) hz
      change THW079.permutationCLM g 1 z.1 = z.1
      apply Lp.ext
      filter_upwards [THW079.coe_permutationCLM g 1 z.1] with X hX
      exact hX.trans (congrArg z.1 (by ext i; rfl))
    have hp := RESID325.formPair_permutation g W π
      (ACAL28.permutationJet g π⁻¹ z) (v i)
    rw [hback] at hp
    rw [hp, he]
    congr 1
    have hh := ACAL28.inner_permutationCLM g π
      (THW079.permutationCLM g π⁻¹ z.1) (v i).1
    rw [show THW079.permutationCLM g π (THW079.permutationCLM g π⁻¹ z.1) = z.1 from
      by simpa only [inv_inv] using hcancel π⁻¹ z.1] at hh
    exact hh.symm
  have hc (i l : ℕ) (hne : a l ≠ a i) :
      inner ℂ (b l) (U (b i)) = 0 := by
    change inner ℂ (b l : Scalar g j) (THW079.permutationCLM g π (b i : Scalar g j)) = 0
    rw [hb, hb]
    have h1 := heig i (v l) (hf.2.2.2.2 l).1
    have h2 := (hf.2.2.2.2 l).2 (ACAL28.permutationJet g π (v i))
      (ACAL28.permutationJet_domain g r j π (hf.2.2.2.2 i).1)
    rw [THX001.formPair_star, h2, star_mul, Complex.star_def,
      Complex.conj_ofReal, ← inner_conj_symm] at h1
    simp only [starRingEnd_self_apply] at h1
    change inner ℂ (v l).1 (THW079.permutationCLM g π (v i).1) * (a l : ℂ) =
      (a i : ℂ) * inner ℂ (v l).1 (THW079.permutationCLM g π (v i).1) at h1
    have hz : ((a l : ℂ) - (a i : ℂ)) *
        inner ℂ (v l).1 (THW079.permutationCLM g π (v i).1) = 0 := by
      linear_combination h1
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
  have hproj (x : Scalar g j) :
      S.orthogonalProjectionOnto (THW079.permutationCLM g π x) =
        U (S.orthogonalProjectionOnto x) := by
    apply ext_inner_left ℂ
    intro z
    calc
      inner ℂ z (S.orthogonalProjectionOnto (THW079.permutationCLM g π x)) =
          inner ℂ (z : Scalar g j) (THW079.permutationCLM g π x) :=
        S.inner_orthogonalProjectionOnto_eq_of_mem_left z _
      _ = inner ℂ (THW079.permutationCLM g π (U.symm z : Scalar g j))
          (THW079.permutationCLM g π x) := by
        have hz := congrArg Subtype.val (U.apply_symm_apply z)
        change THW079.permutationCLM g π (U.symm z : Scalar g j) = z.val at hz
        rw [hz]
      _ = inner ℂ (U.symm z : Scalar g j) x := ACAL28.inner_permutationCLM g π _ _
      _ = inner ℂ (U.symm z) (S.orthogonalProjectionOnto x) :=
        (S.inner_orthogonalProjectionOnto_eq_of_mem_left (U.symm z) x).symm
      _ = inner ℂ z (U (S.orthogonalProjectionOnto x)) := by
        simpa only [U.apply_symm_apply] using
          (U.inner_map_map (U.symm z) (S.orthogonalProjectionOnto x)).symm
  have hpair (x y : Scalar g j) :
      (∑' k, (Real.exp (-t*a k) : ℂ) * inner ℂ x (v k).1 * inner ℂ (v k).1 y) =
        ∑' k, (Real.exp (-t*K.energy k) : ℂ) *
          inner ℂ (S.orthogonalProjectionOnto x) (b k) *
          inner ℂ (b k) (S.orthogonalProjectionOnto y) := by
    apply tsum_congr
    intro k
    rw [S.inner_orthogonalProjectionOnto_eq_of_mem_left,
      S.inner_orthogonalProjectionOnto_eq_of_mem_right, hb]
  rw [hpair, hpair, hproj, hproj]
  exact heat_pairing_unitary K hK U hc t ht _ _

end SFLean.Full.W.RESID4
