module

public import SFLean.W.AMM14.TubeGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM14
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem positive_bin_path (s : Spatial) (j : KernelJob) (z : R3)
    (hp : 0 < euclideanBridge 1 (duration (delta j.q)) (fun _ => j.y) (fun _ => z)
      {w | pathEvent s j.q j.E (particle w 0) ∧ exitCount (particle w 0) = j.n ∧
        0 < visitsTo j.q.geometry j.A (particle w 0)}) :
    ∃ w : SinglePath, w zeroTime = j.y ∧ w oneTime = z ∧
      exitCount w = j.n ∧ 0 < visitsTo j.q.geometry j.A w := by
  have he := Measure.ae_smul_measure
    (OAIBridge.euclidean_endpoint 1 (duration (delta j.q)) (fun _ => j.y) (fun _ => z)).2
    (endpointWeight 1 (duration (delta j.q)) (fun _ => j.y) (fun _ => z))
  obtain ⟨w, hw, hwends⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae he)
  exact ⟨particle w 0, congrFun hwends.1 0, congrFun hwends.2 0, hw.2⟩

theorem bin_path_localization (h : SFLean.Full.Contrib.AMM14.ExitDiameterStatement)
    (j : KernelJob) (w : SinglePath) (hw : w zeroTime = j.y)
    (hn : exitCount w = j.n) (hv : 0 < visitsTo j.q.geometry j.A w) :
    ∃ v ∈ j.A, distance j.q.geometry j.y (center v) ≤ 2*(j.n:ℝ)+16 := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hv
  obtain ⟨hvA, a, ha⟩ := Finset.mem_filter.mp hv
  have hd := h w zeroTime a
  rw [hw, hn] at hd
  have ht := distance_triangle j.q.geometry j.y (w a) (center v)
  have hl := distance_le_lift j.q.geometry j.y (w a)
  exact ⟨v, hvA, by linarith⟩

theorem container_contributing_tube
    (h : SFLean.Full.Contrib.AMM14.ExitDiameterStatement)
    (s : Spatial) (j : KernelJob) (U : Set R3) (hg : j.q.geometry = .container U)
    (hp : 0 < unmarkedKernel s j) :
    unitTube j.y j.z ⊆
      {w : ContainerPath 1 | ∀ a : Time, w a 0 ∈ neighborhood j.q.geometry j.A j.n} := by
  have hp' := hp
  unfold unmarkedKernel at hp'
  have hfree : freeBridge j.q.geometry 1 (delta j.q) (fun _ => j.y) (fun _ => j.z) =
      euclideanBridge 1 (duration (delta j.q)) (fun _ => j.y) (fun _ => j.z) := by
    rw [hg, freeBridge]
  rw [hfree] at hp'
  obtain ⟨w, hy, hz, hn, hv⟩ := positive_bin_path s j j.z hp'
  obtain ⟨v, hvA, hv⟩ := bin_path_localization h j w hy hn hv
  apply unitTube_neighborhood _ _ _ _ _ v hvA hv
  have hd := h w oneTime zeroTime
  rwa [hy, hz, hn] at hd

theorem torus_contributing_tube
    (h : SFLean.Full.Contrib.AMM14.ExitDiameterStatement)
    (s : Spatial) (j : KernelJob) (L : Length) (hg : j.q.geometry = .torus L)
    (hL : 100 ≤ L.val) (hp : 0 < unmarkedKernel s j) :
    ∃ k₀ : Fin 3 → ℤ,
      (∀ c, |(j.z+L.val • integerVector k₀-j.y) c| ≤ L.val/2) ∧
      unitTube j.y (j.z+L.val • integerVector k₀) ⊆
        {w : ContainerPath 1 | ∀ a : Time, w a 0 ∈ neighborhood j.q.geometry j.A j.n} := by
  have hp' := hp
  unfold unmarkedKernel at hp'
  have hfree : freeBridge j.q.geometry 1 (delta j.q) (fun _ => j.y) (fun _ => j.z) =
      Measure.sum (fun k : Sector 1 => euclideanBridge 1 (duration (delta j.q))
        (fun _ => j.y) (liftedEndpoint 1 L (fun _ => j.z) k)) := by
    rw [hg, freeBridge]
  rw [hfree, Measure.sum_apply_of_countable] at hp'
  have hex : ∃ k : Sector 1,
      0 < euclideanBridge 1 (duration (delta j.q)) (fun _ => j.y)
        (liftedEndpoint 1 L (fun _ => j.z) k)
        {w | pathEvent s j.q j.E (particle w 0) ∧ exitCount (particle w 0) = j.n ∧
          0 < visitsTo j.q.geometry j.A (particle w 0)} := by
    by_contra! hzero
    have hh : ∀ k : Sector 1,
        euclideanBridge 1 (duration (delta j.q)) (fun _ => j.y)
          (liftedEndpoint 1 L (fun _ => j.z) k)
          {w | pathEvent s j.q j.E (particle w 0) ∧ exitCount (particle w 0) = j.n ∧
            0 < visitsTo j.q.geometry j.A (particle w 0)} = 0 :=
      fun k => le_zero_iff.mp (hzero k)
    simp only [hh, tsum_zero] at hp'
    exact lt_irrefl _ hp'
  obtain ⟨k, hk⟩ := hex
  have hend : liftedEndpoint 1 L (fun _ => j.z) k =
      (fun _ => j.z+L.val • integerVector (k 0)) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  rw [hend] at hk
  obtain ⟨w, hy, hz, hn, hv⟩ := positive_bin_path s j _ hk
  obtain ⟨v, hvA, hv⟩ := bin_path_localization h j w hy hn hv
  obtain ⟨k₀, hk₀, hmin⟩ := nearest_lift_exists L hL j.y j.z
  refine ⟨k₀, hk₀, unitTube_neighborhood _ _ _ _ _ v hvA hv ?_⟩
  apply (hmin (k 0)).trans
  have hd := h w oneTime zeroTime
  rwa [hy, hz, hn] at hd

end SFLean.Full.W.AMM14
