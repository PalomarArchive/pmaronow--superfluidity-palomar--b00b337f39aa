module

public import SFLean.Full.Slabs.Elementary
public import SFLean.Full.Defs.Paths.LiftNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace SFLean.Full.W.SLW036

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem liftedPath_isLift (L : Length) (x : C(Time, Torus L)) :
    isLift L x (liftedPath L x) :=
  Classical.epsilon_spec (lift_exists L x)

theorem displacement_comp (L : Length) (x : C(Time, Torus L))
    (r : C(Time, Time)) :
    displacement L (x.comp r) =
      liftedPath L x (r oneTime) - liftedPath L x (r zeroTime) := by
  apply displacement_eq_of_lift L (x.comp r) ((liftedPath L x).comp r)
  exact fun u c => liftedPath_isLift L x (r u) c

theorem sum_fin_differences {V : Type*} [AddCommGroup V] (J : ℕ)
    (f : Fin (J+1) → V) :
    (∑ j : Fin J, (f j.succ - f j.castSucc)) = f (Fin.last J) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa only [add_comm] using h

theorem displacement_sum_segments (L : Length) (x : C(Time, Torus L))
    (J : ℕ) (p : Fin J → C(Time, Torus L)) (r : Fin J → C(Time, Time))
    (τ : Fin (J+1) → Time) (hzero : τ 0 = zeroTime)
    (hone : τ (Fin.last J) = oneTime)
    (hstart : ∀ j, r j zeroTime = τ j.castSucc)
    (hend : ∀ j, r j oneTime = τ j.succ)
    (hpath : ∀ j u, p j u = x (r j u)) :
    displacement L x = ∑ j, displacement L (p j) := by
  have hp (j : Fin J) : p j = x.comp (r j) := by
    ext u c
    exact congrFun (hpath j u) c
  simp_rw [hp, displacement_comp, hstart, hend]
  rw [sum_fin_differences J (fun k => liftedPath L x (τ k)), hone, hzero]
  rfl

theorem winding_sum_segments (N : ℕ) (L : Length) (x : Sample N L)
    (J : ℕ) (p : Fin J → Sample N L) (r : Fin J → C(Time, Time))
    (τ : Fin (J+1) → Time) (σ : Fin J → Equiv.Perm (Fin N))
    (hzero : τ 0 = zeroTime) (hone : τ (Fin.last J) = oneTime)
    (hstart : ∀ j, r j zeroTime = τ j.castSucc)
    (hend : ∀ j, r j oneTime = τ j.succ)
    (hpath : ∀ j u i, (p j).2 u (σ j i) = x.2 (r j u) i) :
    winding N L x = ∑ j, winding N L (p j) := by
  have hi (i : Fin N) : displacement L (particlePath N L x.2 i) =
      ∑ j, displacement L (particlePath N L (p j).2 (σ j i)) :=
    displacement_sum_segments L (particlePath N L x.2 i) J
      (fun j => particlePath N L (p j).2 (σ j i)) r τ hzero hone
      hstart hend (fun j u => hpath j u i)
  unfold winding
  rw [← Finset.smul_sum]
  congr 1
  calc
    (∑ i, displacement L (particlePath N L x.2 i)) =
        ∑ i, ∑ j, displacement L (particlePath N L (p j).2 (σ j i)) :=
      Finset.sum_congr rfl (fun i _ => hi i)
    _ = ∑ j, ∑ i, displacement L (particlePath N L (p j).2 (σ j i)) :=
      Finset.sum_comm
    _ = ∑ j, ∑ i, displacement L (particlePath N L (p j).2 i) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Equiv.sum_comp (σ j) (fun i => displacement L (particlePath N L (p j).2 i))

theorem sum_prefix_succ {J : ℕ} (f : Fin J → ℝ) (j : Fin J) :
    (∑ k, if k.val < j.val+1 then f k else 0) =
      (∑ k, if k.val < j.val then f k else 0) + f j := by
  classical
  have h (k : Fin J) : (if k.val < j.val+1 then f k else 0) =
      (if k.val < j.val then f k else 0) + (if k = j then f k else 0) := by
    by_cases hkj : k = j
    · subst k
      simp
    · have hv : k.val ≠ j.val := fun he => hkj (Fin.ext he)
      by_cases hk : k.val < j.val
      · simp [hk, hkj, show k.val < j.val+1 by omega]
      · simp [hk, hkj, show ¬ k.val < j.val+1 by omega]
  simp_rw [h, Finset.sum_add_distrib]
  simp

theorem winding_cat_of_joins {N : ℕ} (L : Length) (G : Gas N (Torus L))
    (β δ : Duration) (hle : δ.val ≤ β.val) (w : Decomposed N (Torus L) β δ)
    (hjoins : Joins β δ w.2 (catPath G β δ w)) :
    winding N L (Cat G β δ w) = ∑ j, winding N L (w.2 j) := by
  let r : Fin (slabCount β δ) → C(Time, Time) := fun j =>
    ⟨globalTime β δ j, by unfold globalTime clampTime; fun_prop⟩
  let τ : Fin (slabCount β δ + 1) → Time := fun k =>
    clampTime ((∑ j : Fin (slabCount β δ),
      if j.val < k.val then (slabDuration β δ j).val else 0) / β.val)
  apply winding_sum_segments N L (Cat G β δ w) (slabCount β δ) w.2 r τ
    (fun j => prefixPermutation w.2 j.val)
  · apply Subtype.ext
    simp [τ, clampTime, zeroTime]
  · have hs := (schedule β δ hle).2.2.2.1
    apply Subtype.ext
    simp [τ, clampTime, oneTime, hs, ne_of_gt β.property]
  · intro j
    simp [r, τ, globalTime, prefixDuration, zeroTime]
  · intro j
    change clampTime ((prefixDuration β δ j + (slabDuration β δ j).val * oneTime.val) /
      β.val) = clampTime ((∑ k : Fin (slabCount β δ),
        if k.val < j.val+1 then (slabDuration β δ k).val else 0) / β.val)
    rw [sum_prefix_succ]
    simp [prefixDuration, oneTime]
  · intro j u i
    exact (hjoins j u i).symm

theorem torus_piece_additivity_of_support
    (hglue : CatGluingStatement) (hsupport : EndpointSupportStatement)
    (N : ℕ) (L : Length) (a : ℝ) (hs : TorusStanding N L a)
    (β δ : Duration) (hle : δ.val ≤ β.val) :
    ∀ᵐ w ∂decomposedLaw (torusGas N L a) β δ,
      (torusGas N L a).piece (Cat (torusGas N L a) β δ w) =
        ∑ j, (torusGas N L a).piece (w.2 j) := by
  have : Fact (0 < L.val) := ⟨L.property⟩
  filter_upwards [hsupport.1 N L a hs β δ hle] with w hw
  exact winding_cat_of_joins L (torusGas N L a) β δ hle w
    (hglue N (Torus L) (torusGas N L a) β δ hle schedule w hw)

theorem slabCount_self (β : Duration) : slabCount β β = 1 := by
  have hβ : β.val ≠ 0 := ne_of_gt β.property
  simp [slabCount, remainder, fullCount, hβ]

theorem slabIndex_self (β : Duration) (j : Fin (slabCount β β)) : j.val = 0 := by
  have hj : j.val < 1 := j.isLt.trans_le (slabCount_self β).le
  omega

theorem globalTime_self (β : Duration) (j : Fin (slabCount β β)) (u : Time) :
    globalTime β β j u = u := by
  have hj := slabIndex_self β j
  have hβ : β.val ≠ 0 := ne_of_gt β.property
  apply Subtype.ext
  simp [globalTime, prefixDuration, hj, slabDuration, fullCount, hβ,
    clampTime, min_eq_right u.property.2, max_eq_right u.property.1]

theorem catPath_self {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (β : Duration) (w : Decomposed N X β β)
    (j : Fin (slabCount β β)) : catPath G β β w = (w.2 j).2 := by
  classical
  have hj (k : Fin (slabCount β β)) : k = j :=
    Fin.ext ((slabIndex_self β k).trans (slabIndex_self β j).symm)
  have hjoin : Joins β β w.2 (w.2 j).2 := by
    intro k u i
    rw [hj k, globalTime_self]
    simp [prefixPermutation, slabIndex_self]
  have hex : ∃ x, Joins β β w.2 x := ⟨_, hjoin⟩
  have hcat : Joins β β w.2 (catPath G β β w) := by
    simpa only [catPath, dite_eq_left hex] using hex.choose_spec
  ext u i
  simpa only [globalTime_self, prefixPermutation, slabIndex_self, List.range_zero,
    List.foldl_nil, Equiv.Perm.one_apply] using hcat j u i

theorem cat_observable_single {N : ℕ} {X V : Type} [TopologicalSpace X]
    [MeasurableSpace X] [AddCommMonoid V] (G : Gas N X)
    (F : SlabPath N X → V) (β : Duration) (w : Decomposed N X β β) :
    F (catPath G β β w) = ∑ j, F (w.2 j).2 := by
  classical
  let j : Fin (slabCount β β) := ⟨0, by rw [slabCount_self]; omega⟩
  rw [catPath_self G β w j]
  symm
  apply Finset.sum_eq_single j
  · intro k _ hkj
    exact (hkj (Fin.ext ((slabIndex_self β k).trans (slabIndex_self β j).symm))).elim
  · simp

theorem physical_single_slab_additivity :
    Physical fun N X _ _ G => ∀ (β : Duration) (w : Decomposed N X β β),
      G.piece (Cat G β β w) = ∑ j, G.piece (w.2 j) := by
  constructor
  · intro N L a _ β w
    exact cat_observable_single (torusGas N L a)
      (fun x => winding N L (identityCode N, x)) β w
  · intro N L a Ω x₀ _ β w
    exact cat_observable_single (containerGas N L a Ω x₀)
      (fun x => area N x₀ (identityCode N, x)) β w

end SFLean.Full.W.SLW036
