module

public import SFLean.W.LNX044.HalfProbabilities

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX044

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem diameterOn_congr {z w : Path} {A : Set Time} (h : ∀ s ∈ A, z s = w s) :
    diameterOn z A = diameterOn w A := by
  unfold diameterOn
  congr 1
  exact image_congr h

theorem firstWindow_half (p : Parameters) (hp : standing p) {s : Time}
    (hs : s ∈ firstWindow p) : s.val ≤ (1/2 : ℝ) := by
  have h := hp.2.2.2.2.2.2.2.2.1
  have hd : (D p)⁻¹ < p.t.val / 4 := h.2.2.1
  apply hs.trans
  apply (div_le_iff₀ (mul_pos (by norm_num) p.t.property)).2
  linarith [p.t.property]

theorem lastWindow_half (p : Parameters) (hp : standing p) {s : Time}
    (hs : s ∈ lastWindow p) : (1/2 : ℝ) ≤ s.val := by
  have hd : (D p)⁻¹ < p.t.val / 4 := hp.2.2.2.2.2.2.2.2.1.2.2.1
  have hh : (D p)⁻¹/(2*p.t.val) ≤ (1/2 : ℝ) := by
    apply (div_le_iff₀ (mul_pos (by norm_num) p.t.property)).2
    linarith [p.t.property]
  change 1-(D p)⁻¹/(2*p.t.val) ≤ s.val at hs
  linarith

theorem window_minus_half (p : Parameters) {k : ℕ} (hk : k ∈ Finset.range (halfMesh p))
    {s : Time} (hs : s ∈ window p k) : s.val ≤ (1/2 : ℝ) := by
  have hkm : k+1 ≤ halfMesh p := Finset.mem_range.mp hk
  have hm : (0 : ℝ) < halfMesh p := by exact_mod_cast (by omega : 0 < halfMesh p)
  have hk' : (k+1 : ℕ) ≤ (halfMesh p : ℝ) := by exact_mod_cast hkm
  exact hs.2.trans ((div_le_iff₀ (mul_pos (by norm_num) hm)).2 (by linarith))

theorem window_plus_half (p : Parameters) {k : ℕ}
    (hk : k ∈ Finset.Ico (halfMesh p) (2*halfMesh p))
    {s : Time} (hs : s ∈ window p k) : (1/2 : ℝ) ≤ s.val := by
  have hkm := Finset.mem_Ico.mp hk
  have hm : (0 : ℝ) < halfMesh p := by exact_mod_cast (by omega : 0 < halfMesh p)
  have hk' : (halfMesh p : ℝ) ≤ k := by exact_mod_cast hkm.1
  exact ((le_div_iff₀ (mul_pos (by norm_num) hm)).2 (by linarith)).trans hs.1

theorem halfMinus_congr (p : Parameters) (hp : standing p) (y : R3) (z w : Path)
    (h : ∀ s : Time, s.val ≤ 1/2 → z s = w s) : halfMinus p y z ↔ halfMinus p y w := by
  have hz : z 0 = w 0 := h 0 (by norm_num)
  have ho (k : ℕ) (hk : k ∈ Finset.range (halfMesh p)) : oscillation p z k = oscillation p w k := by
    unfold Local.oscillation
    rw [diameterOn_congr (fun s hs => h s (window_minus_half p hk hs))]
  have hf : diameterOn z (firstWindow p) = diameterOn w (firstWindow p) :=
    diameterOn_congr (fun s hs => h s (firstWindow_half p hp hs))
  have hsum : (∑ k ∈ Finset.range (halfMesh p), (1+oscillation p z k)^3) =
      ∑ k ∈ Finset.range (halfMesh p), (1+oscillation p w k)^3 :=
    Finset.sum_congr rfl (fun k hk => by rw [ho k hk])
  unfold halfMinus
  rw [hz, hf, hsum]
  constructor <;> rintro ⟨h0, hb, ho', hc, hf'⟩
  · exact ⟨h0, fun s hs => by simpa only [← h s hs] using hb s hs,
      fun k hk => by simpa only [← ho k hk] using ho' k hk, hc, hf'⟩
  · exact ⟨h0, fun s hs => by simpa only [h s hs] using hb s hs,
      fun k hk => by simpa only [ho k hk] using ho' k hk, hc, hf'⟩

theorem halfPlus_congr (p : Parameters) (hp : standing p) (y : R3) (z w : Path)
    (h : ∀ s : Time, 1/2 ≤ s.val → z s = w s) : halfPlus p y z ↔ halfPlus p y w := by
  have hz : z 1 = w 1 := h 1 (by norm_num)
  have ho (k : ℕ) (hk : k ∈ Finset.Ico (halfMesh p) (2*halfMesh p)) :
      oscillation p z k = oscillation p w k := by
    unfold Local.oscillation
    rw [diameterOn_congr (fun s hs => h s (window_plus_half p hk hs))]
  have hf : diameterOn z (lastWindow p) = diameterOn w (lastWindow p) :=
    diameterOn_congr (fun s hs => h s (lastWindow_half p hp hs))
  have hsum : (∑ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p), (1+oscillation p z k)^3) =
      ∑ k ∈ Finset.Ico (halfMesh p) (2*halfMesh p), (1+oscillation p w k)^3 :=
    Finset.sum_congr rfl (fun k hk => by rw [ho k hk])
  unfold halfPlus
  rw [hz, hf, hsum]
  constructor <;> rintro ⟨h0, hb, ho', hc, hf'⟩
  · exact ⟨h0, fun s hs => by simpa only [← h s hs] using hb s hs,
      fun k hk => by simpa only [← ho k hk] using ho' k hk, hc, hf'⟩
  · exact ⟨h0, fun s hs => by simpa only [h s hs] using hb s hs,
      fun k hk => by simpa only [ho k hk] using ho' k hk, hc, hf'⟩

end SFLean.Full.W.LNX044
