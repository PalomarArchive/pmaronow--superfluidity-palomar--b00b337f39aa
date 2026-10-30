module

public import SFLean.Full.NCRI.InsertionRefinements
public import SFLean.W.PATH011.BridgeSymmetries

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX030

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem reverseTime_involutive (s : Time) : reverseTime (reverseTime s) = s := by
  apply Subtype.ext
  change 1 - (1 - s.val) = s.val
  ring

theorem reverseTime_one : reverseTime (1 : Time) = 0 := by
  apply Subtype.ext
  norm_num [reverseTime]

theorem reversePath_continuous : Continuous reversePath := by
  exact (ContinuousMap.compCLM ℝ R3
    (⟨reverseTime, by unfold reverseTime; fun_prop⟩ : C(Time, Time))).continuous

theorem bridgeLaw_reverse (δ : Duration) (y z : R3) :
    (bridgeLaw δ y z).map reversePath = bridgeLaw δ z y := by
  let F (a : SFLean.Full.Defs.Paths.ContainerPath 1) : Path :=
    SFLean.Full.Defs.Paths.containerParticlePath 1 a 0
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun a : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => a.1 a.2 0)
    fun_prop
  let G (a b : R3) := fun c : PATH011.BridgeCoordinates 1 =>
    F (PATH011.affinePaths 1 δ (fun _ => a) (fun _ => b) c)
  have hG (a b : R3) : Measurable (G a b) :=
    hF.measurable.comp (PATH011.continuous_affinePaths 1 δ _ _).measurable
  have heq (a b : R3) : bridgeLaw δ a b = (PATH011.coordinateLaw 1).map (G a b) := by
    unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
    rw [PATH011.normalized_bridge_coordinates, Measure.map_map hF.measurable
      (PATH011.continuous_affinePaths 1 δ _ _).measurable]
    rfl
  have hcomp : reversePath ∘ G y z = G z y ∘ PATH011.reverseCoordinates 1 := by
    funext b
    ext s c
    change y c + (1-s.val)*(z c-y c) + Real.sqrt (2*δ.val)*b (0,c) (reverseTime s) =
      z c + s.val*(y c-z c) + Real.sqrt (2*δ.val)*b (0,c)
        (OAI.HardSphere.Wiener.reverseTime s)
    have ht : reverseTime s = OAI.HardSphere.Wiener.reverseTime s := rfl
    rw [ht]
    ring
  rw [heq, Measure.map_map reversePath_continuous.measurable (hG y z), hcomp,
    ← Measure.map_map (hG z y) (PATH011.reverseCoordinates_preserving 1).measurable,
    (PATH011.reverseCoordinates_preserving 1).map_eq, ← heq]

theorem bridgeMeasure_reverse (δ : Duration) (y z : R3) :
    (bridgeMeasure δ y z).map reversePath = bridgeMeasure δ z y := by
  rw [bridgeMeasure, Measure.map_smul, bridgeLaw_reverse, bridgeMeasure]
  congr 2
  simp only [SFLean.Full.Defs.Paths.heatDensity, norm_sub_rev]
  exact reversePath_continuous.measurable.aemeasurable

theorem window_reverse_image (p : Parameters) (k : ℕ) (hk : k < 2*halfMesh p) :
    reverseTime '' window p k = window p (2*halfMesh p-1-k) := by
  have hn : (0 : ℝ) < halfMesh p := by exact_mod_cast (by omega : 0 < halfMesh p)
  have hcast : ((2*halfMesh p-1-k : ℕ) : ℝ) = 2*(halfMesh p : ℝ)-1-k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  ext s
  constructor
  · rintro ⟨a, ha, rfl⟩
    change _ ≤ 1-a.val ∧ 1-a.val ≤ _
    simp only [window, mem_ofPred_eq] at ha
    push_cast at ha ⊢
    rw [hcast]
    have hl := (div_le_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).1 ha.1
    have hr := (le_div_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).1 ha.2
    constructor
    · apply (div_le_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).2
      nlinarith
    · apply (le_div_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).2
      nlinarith
  · intro hs
    refine ⟨reverseTime s, ?_, reverseTime_involutive s⟩
    change _ ≤ 1-s.val ∧ 1-s.val ≤ _
    simp only [window, mem_ofPred_eq] at hs
    push_cast at hs ⊢
    rw [hcast] at hs
    have hl := (div_le_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).1 hs.1
    have hr := (le_div_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).1 hs.2
    constructor
    · apply (div_le_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).2
      nlinarith
    · apply (le_div_iff₀ (by positivity : 0 < 2*(halfMesh p : ℝ))).2
      nlinarith

theorem diameterOn_reverse (w : Path) (A : Set Time) :
    diameterOn (reversePath w) A = diameterOn w (reverseTime '' A) := by
  unfold diameterOn
  congr 1
  change (fun s => w (reverseTime s)) '' A = _
  exact (Set.image_image _ _ _).symm

theorem oscillation_reverse (p : Parameters) (w : Path) (k : ℕ)
    (hk : k < 2*halfMesh p) :
    oscillation p (reversePath w) k = oscillation p w (2*halfMesh p-1-k) := by
  unfold Local.oscillation
  rw [diameterOn_reverse, window_reverse_image p k hk]

theorem lastWindow_reverse_image (p : Parameters) :
    reverseTime '' lastWindow p = firstWindow p := by
  ext s
  constructor
  · rintro ⟨a, ha, rfl⟩
    change 1-a.val ≤ _
    change 1-_ ≤ a.val at ha
    linarith
  · intro hs
    refine ⟨reverseTime s, ?_, reverseTime_involutive s⟩
    change 1-_ ≤ 1-s.val
    change s.val ≤ _ at hs
    linarith

theorem sum_oscillation_reverse (p : Parameters) (w : Path) :
    (∑ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p),
      (1+oscillation p (reversePath w) k)^3) =
    ∑ k ∈ Finset.range (halfMesh p), (1+oscillation p w k)^3 := by
  apply Finset.sum_bij (fun k _ => 2*halfMesh p-1-k)
  · intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_range]
    omega
  · intro a ha b hb hab
    simp only [Finset.mem_Ico] at ha hb
    omega
  · intro k hk
    simp only [Finset.mem_range] at hk
    refine ⟨2*halfMesh p-1-k, ?_, ?_⟩
    · simp only [Finset.mem_Ico]
      omega
    · omega
  · intro k hk
    rw [oscillation_reverse p w k (Finset.mem_Ico.mp hk).2]

theorem halfPlus_reverse_iff (p : Parameters) (y : R3) (w : Path) :
    halfPlus p y (reversePath w) ↔ halfMinus p y w := by
  have hd : diameterOn (reversePath w) (lastWindow p) = diameterOn w (firstWindow p) := by
    rw [diameterOn_reverse, lastWindow_reverse_image]
  have heval (s : Time) : reversePath w s = w (reverseTime s) := rfl
  simp only [halfPlus, halfMinus, hd, sum_oscillation_reverse, heval, reverseTime_one]
  constructor
  · rintro ⟨he, hr, ho, hs, hd⟩
    refine ⟨he, ?_, ?_, hs, hd⟩
    · intro a ha
      have h := hr (reverseTime a) (by change 1/2 ≤ 1-a.val; linarith)
      simpa only [reverseTime_involutive] using h
    · intro k hk
      have hk' : 2*halfMesh p-1-k ∈ Finset.Ico (halfMesh p) (2*halfMesh p) := by
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Ico]
        omega
      have h := ho _ hk'
      rw [oscillation_reverse p w _ (Finset.mem_Ico.mp hk').2] at h
      convert h using 1
      congr 1
      simp only [Finset.mem_range] at hk
      omega
  · rintro ⟨he, hr, ho, hs, hd⟩
    refine ⟨he, ?_, ?_, hs, hd⟩
    · intro a ha
      exact hr (reverseTime a) (by change 1-a.val ≤ 1/2; linarith)
    · intro k hk
      rw [oscillation_reverse p w k (Finset.mem_Ico.mp hk).2]
      apply ho
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      omega

theorem BridgeReversalStatement_holds : SFLean.Full.NCRI.Local.BridgeReversalStatement := by
  exact ⟨bridgeMeasure_reverse, fun p _ y w => (halfPlus_reverse_iff p y w).symm⟩

end SFLean.Full.W.LNX030
