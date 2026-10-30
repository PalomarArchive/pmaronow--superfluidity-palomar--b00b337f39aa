module

public import SFLean.W.LTX002.Tables
public import SFLean.W.LTX002.Charts
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

@[expose] public section

noncomputable section

namespace SFLean.Full.W.LTX002

open SFLean.Full.Torus SFLean.Full.Defs.Paths
open scoped BigOperators Classical

theorem cyclePair_first {α : Type*} (I : List α) (f : α → ℝ) :
    ((I.zip (I.rotate 1)).map (fun e => f e.1)).sum = (I.map f).sum := by
  apply congrArg List.sum
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map f) (List.map_fst_zip (by simp : I.length ≤ (I.rotate 1).length))

theorem cyclePair_delta {α : Type*} (I : List α) (f : α → ℝ) :
    ((I.zip (I.rotate 1)).map (fun e => f e.2-f e.1)).sum = 0 := by
  rw [List.sum_hom₂ _ (· - ·) (by intros; abel) (by simp)]
  have hs : ((I.zip (I.rotate 1)).map (fun e => f e.2)).sum =
      ((I.rotate 1).map f).sum := by
    apply congrArg List.sum
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map f) (List.map_snd_zip (by simp : (I.rotate 1).length ≤ I.length))
  rw [hs, cyclePair_first]
  exact sub_eq_zero.mpr (((List.rotate_perm I 1).map f).sum_eq)

theorem sum_eq_cyclePair {α : Type*} [Fintype α] [DecidableEq α]
    (I : List α) (hI : I.Nodup) (f : α → ℝ) (hf : ∀ i ∉ I, f i = 0) :
    (∑ i, f i) = ((I.zip (I.rotate 1)).map (fun e => f e.1)).sum := by
  rw [cyclePair_first, ← List.sum_toFinset f hI]
  symm
  exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
    hf i (by simpa using hi))

theorem cyclePair_formPerm {α : Type*} [DecidableEq α] (I : List α) (hI : I.Nodup)
    (e : α × α) (he : e ∈ I.zip (I.rotate 1)) : I.formPerm e.1 = e.2 := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp he
  have hnI : n < I.length := by simpa using hn
  simpa only [List.getElem_zip, List.getElem_rotate] using
    I.formPerm_apply_getElem hI n hnI

theorem route_edges_map {α : Type*} (I : List α) {K : ℕ}
    (v : α → SFLean.Full.Routes.Cell K) :
    SFLean.Full.Routes.edges (I.map v) =
      (I.zip (I.rotate 1)).map (fun e => (v e.1,v e.2)) := by
  rw [SFLean.Full.W.RTW087.edges_eq_zip_rotate, ← List.map_rotate, List.zip_map]
  rfl

theorem WindingCycleReductionStatement_holds :
    SFLean.Full.Torus.WindingCycleReductionStatement := by
  intro hl hc ht p hs z z' I hm
  rcases hm with ⟨hz,hz',hex,hI,hIlen,hr,hroute,hperm,hfixed⟩
  let E := expose p z
  let v := fun i => routeCell p (anchor p E i)
  let P := I.map v
  have hroute' : SFLean.Full.Routes.isRoute P := by
    simpa only [P, v, E, List.map_map, Function.comp_def] using hroute
  have hE : ValidTables p E := (ht p hs E ⟨z,hz,rfl⟩).1
  have halloc : z'.2 = z.2 := congrArg (fun F : Exposed p => F.2.2.1) hex.symm
  have hold (i : Row p) (hi : i ∈ I) :
      pathOf p z.1 i ∈ permitted p E i (z.1.2.1.val i) :=
    selected_path_permitted p z hz i (hr i hi)
  have hnew (i : Row p) (hi : i ∈ I) :
      pathOf p z'.1 i ∈ permitted p E i (z.1.2.1.val (I.formPerm i)) := by
    have hi' : i ∈ retained p z'.2 := by rw [halloc]; exact hr i hi
    have hh := selected_path_permitted p z' hz' i hi'
    rw [← hex, hperm i hi] at hh
    exact hh
  have hslot (i : Row p) (hi : i ∈ I) : z.1.2.1.val i ∈ slots p E :=
    assigned_mem_slots p z i (hr i hi)
  apply PiLp.ext
  intro c
  let f := fun i => nearestLift p (cellCenter p (anchor p E i))
    (E.1.2 (z.1.2.1.val i)) c-cellCenter p (anchor p E i) c
  let delta := fun i => displacement (side p) (pathOf p z'.1 i) c-
    displacement (side p) (pathOf p z.1 i) c
  let step := fun e : Row p × Row p =>
    (SFLean.Full.Routes.intCoord (SFLean.Full.Routes.stepDelta (v e.1) (v e.2)) c : ℝ)
  have hdelta (e : Row p × Row p) (he : e ∈ I.zip (I.rotate 1)) :
      delta e.1 = step e+(f e.2-f e.1) := by
    have hei : e.1 ∈ I := (List.of_mem_zip he).1
    have hej : e.2 ∈ I := (List.mem_rotate.mp (List.of_mem_zip he).2)
    have hsucc := cyclePair_formPerm I hI e he
    have hface : SFLean.Full.Routes.face (v e.1) (v e.2) :=
      SFLean.Full.W.RTW087.face_of_mem_edges P hroute'.1 (v e.1,v e.2) (by
        rw [route_edges_map]
        exact List.mem_map.mpr ⟨e,he,rfl⟩)
    have hcross : pathOf p z'.1 e.1 ∈ permitted p E e.1 (z.1.2.1.val e.2) := by
      simpa only [hsucc] using hnew e.1 hei
    have hbound := permitted_terminal_bound hl hc p hs E hE e.1 (hr e.1 hei)
      (z.1.2.1.val e.2) (hslot e.2 hej) _ hcross c
    have hbound' := permitted_terminal_bound hl hc p hs E hE e.2 (hr e.2 hej)
      (z.1.2.1.val e.2) (hslot e.2 hej) _ (hold e.2 hej) c
    have hn := neighboring_representatives p hs.2.2.1
      (anchor p E e.1) (anchor p E e.2) hface _ c hbound hbound'
    have ho := congrArg (fun q : R3 => q c)
      (hl hc p hs E hE e.1 (hr e.1 hei) _ (hslot e.1 hei) _ (hold e.1 hei))
    have hn' := congrArg (fun q : R3 => q c)
      (hl hc p hs E hE e.1 (hr e.1 hei) _ (hslot e.2 hej) _ hcross)
    dsimp only [PiLp.sub_apply] at ho hn'
    dsimp only [delta, step, f, v]
    linarith
  have hzero (i : Row p) (hi : i ∉ I) : delta i = 0 := by
    dsimp only [delta]
    rw [(hfixed i hi).1, sub_self]
  have hsum : (∑ i, delta i) = ((I.zip (I.rotate 1)).map step).sum := by
    rw [sum_eq_cyclePair I hI delta hzero]
    calc
      _ = ((I.zip (I.rotate 1)).map (fun e => step e+(f e.2-f e.1))).sum := by
        congr 1
        exact List.map_congr_left hdelta
      _ = _ := by rw [List.sum_map_add, cyclePair_delta, add_zero]
  have hsumZ : (p.K.val : ℤ)*SFLean.Full.Routes.homology P c =
      ((SFLean.Full.Routes.edges P).map
        (fun e => SFLean.Full.Routes.intCoord (SFLean.Full.Routes.stepDelta e.1 e.2) c)).sum := by
    rw [SFLean.Full.Routes.homology,
      ite_eq_right (show p.K.val ≠ 0 from p.K.property.ne')]
    exact Int.mul_ediv_cancel'
      (SFLean.Full.W.RTW087.period_dvd_stepDelta_sum p.K.property.ne' P hroute'.1 c)
  have hsumR := congrArg (fun n : ℤ => (n : ℝ)) hsumZ
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_list_sum, List.map_map] at hsumR
  rw [route_edges_map, List.map_map] at hsumR
  have htotal : (∑ i, delta i) = (p.K.val : ℝ)*
      (SFLean.Full.Routes.homology P c : ℝ) := hsum.trans hsumR.symm
  have hK0 : (p.K.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.K.property.ne'
  simp only [slabWinding, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply, routeHomology, List.map_map, Function.comp_def]
  change (p.K.val : ℝ)⁻¹*(∑ i, displacement (side p) (pathOf p z'.1 i) c)-
    (p.K.val : ℝ)⁻¹*(∑ i, displacement (side p) (pathOf p z.1 i) c) =
    (SFLean.Full.Routes.homology P c : ℝ)
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  change (p.K.val : ℝ)⁻¹*(∑ i, delta i) = _
  rw [htotal, ← mul_assoc, inv_mul_cancel₀ hK0, one_mul]

end SFLean.Full.W.LTX002
