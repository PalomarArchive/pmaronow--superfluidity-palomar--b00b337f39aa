module

public import SFLean.W.THW003.Transport

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW003

open SFLean.Full.Thermal.Energy

theorem project_period (j : ℕ) (L : OAI.HardSphere.Length)
    (z : Fin j → Fin 3 → ℤ) (X : Config j) :
    OAI.HardSphere.project j L (fun i c => X i c + L.val * (z i c : ℝ)) =
      OAI.HardSphere.project j L X := by
  funext i c
  change ((X i c + L.val * (z i c : ℝ) : ℝ) : AddCircle L.val) = (X i c : AddCircle L.val)
  rw [AddCircle.coe_add, mul_comm L.val, ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

theorem periodic_descent {j : ℕ} {L : OAI.HardSphere.Length} {f : Config j → ℂ}
    (hf : periodic (.torus L) j f) (X : Config j) :
    f (OAI.HardSphere.representative j L (OAI.HardSphere.project j L X)) = f X := by
  have hshift : ∀ i c, ∃ z : ℤ,
      OAI.HardSphere.representative j L (OAI.HardSphere.project j L X) i c =
        X i c + L.val * (z : ℝ) := by
    intro i c
    have he := congrFun (congrFun (OAI.HardSphere.project_representative j L
      (OAI.HardSphere.project j L X)) i) c
    have hz : ((OAI.HardSphere.representative j L (OAI.HardSphere.project j L X) i c -
        X i c : ℝ) : AddCircle L.val) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr he
    obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff L.val).mp hz
    refine ⟨z, ?_⟩
    rw [zsmul_eq_mul] at hz
    linarith
  choose z hz using hshift
  convert hf z X using 1
  exact congrArg f (funext fun i => funext fun c => hz i c)

theorem project_open (j : ℕ) (L : OAI.HardSphere.Length) :
    IsOpenMap (OAI.HardSphere.project j L) := by
  have hs : Function.Surjective (fun x : ℝ => (x : AddCircle L.val)) := by
    intro x
    exact ⟨(AddCircle.equivIco L.val 0 x).val, AddCircle.coe_equivIco⟩
  have hp : IsOpenMap (fun X : Point => fun c => (X c : AddCircle L.val)) :=
    IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
      (Eventually.of_forall fun _ => hs)
  have hps : Function.Surjective (fun X : Point => fun c => (X c : AddCircle L.val)) := by
    intro X
    exact ⟨fun c => (AddCircle.equivIco L.val 0 (X c)).val,
      funext fun _ => AddCircle.coe_equivIco⟩
  exact IsOpenMap.piMap (fun _ : Fin j => hp) (Eventually.of_forall fun _ => hps)

theorem project_tsupport (j : ℕ) (L : OAI.HardSphere.Length)
    (f : OAI.HardSphere.Configuration j L → ℂ) :
    tsupport (f ∘ OAI.HardSphere.project j L) =
      OAI.HardSphere.project j L ⁻¹' tsupport f := by
  rw [tsupport, tsupport, Function.support_comp_eq_preimage]
  exact ((project_open j L).preimage_closure_eq_closure_preimage
    (OAI.HardSphere.continuous_project j L) _).symm

theorem allowed_project_iff (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) (X : Config j) :
    X ∈ allowed (.torus L) r j univ ↔
      OAI.HardSphere.project j L X ∈ OAI.HardSphere.allowed j L r := by
  constructor
  · intro h i k hik
    exact h.2 i k (ne_of_lt hik)
  · intro h
    refine ⟨by simp [physicalRegion], ?_⟩
    intro i k hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact h i k hlt
    · simpa only [distance, OAI.HardSphere.torusDistance, OAI.HardSphere.project, dist_comm]
        using h k i hgt

theorem scalarTransport_toLp_eq {j : ℕ} {L : OAI.HardSphere.Length}
    {f : Config j → ℂ} {g : OAI.HardSphere.Configuration j L → ℂ}
    (hf : MemLp f 2 (configLaw (.torus L) j)) (hg : MemLp g 2 (quotientLaw j L))
    (he : ∀ X, g (OAI.HardSphere.project j L X) = f X) :
    scalarTransport j L (hf.toLp f) = hg.toLp g := by
  change Lp.compMeasurePreserving (OAI.HardSphere.representative j L)
    (representative_preserving j L) (hf.toLp f) = hg.toLp g
  rw [Lp.toLp_compMeasurePreserving]
  apply MemLp.toLp_congr
  exact Eventually.of_forall fun X => (he _).symm.trans
    (congrArg g (OAI.HardSphere.project_representative j L X))

theorem smoothCore_to_donor {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    {u : Jet (.torus L) j} (hu : u ∈ smoothCore (.torus L) r j univ false) :
    jetTransport j L u ∈ Set.range (OAI.HardSphere.SmoothTest.jet (N := j) (L := L) (a := r)) := by
  rcases hu with ⟨f, hs, hp, _, hsupp, _, hf, hd, rfl⟩
  let F := f ∘ OAI.HardSphere.representative j L
  have hl : (fun X => F (OAI.HardSphere.project j L X)) = f :=
    funext (periodic_descent hp)
  have hF : MemLp F 2 (quotientLaw j L) :=
    hf.comp_measurePreserving (representative_preserving j L)
  have hgrad (p : Direction j) :
      OAI.HardSphere.coordDerivative j L F p =
        derivative j f p ∘ OAI.HardSphere.representative j L := by
    unfold OAI.HardSphere.coordDerivative
    rw [hl]
    rfl
  let D : OAI.HardSphere.SmoothTest j L r := {
    toFun := F
    smooth := by rw [hl]; exact hs
    compact := HasCompactSupport.of_compactSpace _
    support_allowed := by
      intro X hX
      have hX' : OAI.HardSphere.representative j L X ∈ tsupport f := by
        rw [← hl]
        change OAI.HardSphere.representative j L X ∈
          tsupport (F ∘ OAI.HardSphere.project j L)
        rw [project_tsupport]
        simpa only [mem_preimage, OAI.HardSphere.project_representative] using hX
      have ha := (allowed_project_iff j L r _).mp (hsupp hX')
      simpa only [OAI.HardSphere.project_representative] using ha
    memLp := hF
    partial_memLp := fun p => by
      rw [hgrad]
      exact (hd p).comp_measurePreserving (representative_preserving j L) }
  refine ⟨D, ?_⟩
  symm
  apply Prod.ext
  · exact scalarTransport_toLp_eq hf D.memLp (congrFun hl)
  · funext p
    apply scalarTransport_toLp_eq (hd p) (D.partial_memLp p)
    intro X
    change OAI.HardSphere.coordDerivative j L F p (OAI.HardSphere.project j L X) =
      derivative j f p X
    rw [OAI.HardSphere.coordDerivative_project, hl]
    rfl

theorem donor_to_smoothCore {j : ℕ} {L : OAI.HardSphere.Length} {r : ℝ}
    (D : OAI.HardSphere.SmoothTest j L r) :
    ∃ u ∈ smoothCore (.torus L) r j univ false, jetTransport j L u = D.jet := by
  let f := D.toFun ∘ OAI.HardSphere.project j L
  have hper : periodic (.torus L) j f := by
    intro z X
    change D.toFun (OAI.HardSphere.project j L (fun i c => X i c + L.val * (z i c : ℝ))) = _
    rw [project_period]
    rfl
  have he (p : Direction j) : derivative j f p =
      OAI.HardSphere.coordDerivative j L D.toFun p ∘ OAI.HardSphere.project j L := by
    funext X
    exact (OAI.HardSphere.coordDerivative_project D.toFun p X).symm
  have hf : MemLp f 2 (configLaw (.torus L) j) :=
    D.memLp.comp_measurePreserving (project_preserving j L)
  have hd (p : Direction j) : MemLp (derivative j f p) 2 (configLaw (.torus L) j) := by
    rw [he]
    exact (D.partial_memLp p).comp_measurePreserving (project_preserving j L)
  let u : Jet (.torus L) j := (hf.toLp f, fun p => (hd p).toLp (derivative j f p))
  refine ⟨u, ?_, ?_⟩
  · refine ⟨f, D.smooth, hper, trivial, ?_, by simp, hf, hd, rfl⟩
    intro X hX
    have hQ := tsupport_comp_subset_preimage D.toFun
      (OAI.HardSphere.continuous_project j L) hX
    exact (allowed_project_iff j L r X).mpr (D.support_allowed hQ)
  · apply Prod.ext
    · exact scalarTransport_toLp_eq hf D.memLp (fun _ => rfl)
    · funext p
      exact scalarTransport_toLp_eq (hd p) (D.partial_memLp p) (fun X => (congrFun (he p) X).symm)

theorem jetTransport_smoothCore (j : ℕ) (L : OAI.HardSphere.Length) (r : ℝ) :
    jetTransport j L '' smoothCore (.torus L) r j univ false =
      Set.range (OAI.HardSphere.SmoothTest.jet (N := j) (L := L) (a := r)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, hu, rfl⟩
    exact smoothCore_to_donor hu
  · rintro _ ⟨D, rfl⟩
    obtain ⟨u, hu, he⟩ := donor_to_smoothCore D
    exact ⟨u, hu, he⟩

end SFLean.Full.W.THW003
