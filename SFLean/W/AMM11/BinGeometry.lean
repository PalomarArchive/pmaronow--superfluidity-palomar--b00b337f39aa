module

public import SFLean.Full.Contrib.AMM.KernelLeaves
public import SFLean.W.AMM11.PathGeometry
public import SFLean.W.AMM11.Lattice

@[expose] public section

noncomputable section
open Classical Set
namespace SFLean.Full.W.AMM11
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem distanceTo_le_site (g : Geometry) (A : Finset Site) (x : R3)
    (v : Site) (hv : v ∈ A) : distanceTo g A x ≤ distance g x (center v) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro a ⟨u, _, rfl⟩
    exact distance_nonneg g x (center u)
  · exact ⟨v, hv, rfl⟩

theorem cutoff_one_of_site (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3)
    (v : Site) (hv : v ∈ A) (hd : distance g x (center v) ≤ 32*((n:ℝ)+1)) :
    cutoff g A n x = 1 := by
  have hh := (distanceTo_le_site g A x v hv).trans hd
  unfold cutoff
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem endpoint_cutoffs (h : ExitCountFiniteStatement) (g : Geometry)
    (A : Finset Site) (z : SinglePath) (n : ℕ) (hn : exitCount z = n)
    (hv : 0 < visitsTo g A z) :
    cutoff g A n (z zeroTime) = 1 ∧ cutoff g A n (z oneTime) = 1 := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hv
  obtain ⟨hvA, a, ha⟩ := Finset.mem_filter.mp hv
  have hp := endpoint_to_point h z a
  rw [hn] at hp
  have hzero : distance g (z zeroTime) (center v) ≤ 32*((n:ℝ)+1) := by
    have ht := distance_triangle g (z zeroTime) (z a) (center v)
    have hb := distance_le_norm g (z zeroTime) (z a)
    rw [norm_sub_rev (z zeroTime) (z a)] at hb
    linarith [hp.1]
  have hone : distance g (z oneTime) (center v) ≤ 32*((n:ℝ)+1) := by
    have ht := distance_triangle g (z oneTime) (z a) (center v)
    have hb := distance_le_norm g (z oneTime) (z a)
    rw [norm_sub_rev (z oneTime) (z a)] at hb
    linarith [hp.2]
  exact ⟨cutoff_one_of_site g A n _ v hvA hzero,
    cutoff_one_of_site g A n _ v hvA hone⟩

theorem BinGeometryReductionStatement_holds :
    SFLean.Full.Contrib.AMM.BinGeometryReductionStatement := by
  intro h j hg hA z hn
  refine ⟨?_, ?_, endpoint_cutoffs h j.q.geometry j.A z j.n hn⟩
  · have hv := visits_card_of_cover j.q.geometry hg j.A hA z (exitCenters z)
      (exitCenters_cover h z)
    have hc := exitCenters_card z
    rw [hn] at hc
    calc
      visitsTo j.q.geometry j.A z ≤ 29^3*(exitCenters z).card := hv
      _ ≤ 29^3*(j.n+2) := Nat.mul_le_mul_left _ hc
      _ ≤ 200000*(j.n+1) := by omega
  · simpa only [hn] using endpoint_displacement h z

end SFLean.Full.W.AMM11
