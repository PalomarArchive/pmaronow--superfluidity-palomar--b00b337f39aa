module

public import SFLean.W.DEDUP07.RealSlices
public import SFLean.W.DEDUP07.LabelledSlices
public import SFLean.Full.Contrib.DEDUP07.Current

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP07
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW008

theorem current_of_real_fibers {g : Geometry} {n : ℕ} {r : ℝ}
    (v : Jet g (1+n)) (hv : v ∈ formDomain g r (1+n) univ false)
    (z : Config n → ℂ) (a : Config n → Config 1 → ℝ)
    (hscalar : ∀ᵐ X ∂configLaw g n, ∀ᵐ Z ∂configLaw g 1,
      v.1 (Fin.append Z X) = z X*(a X Z : ℂ)) (c : Fin 3) :
    (inner ℂ (v.2 (Fin.castAdd n 0,c)) v.1).im = 0 := by
  let := configLaw_sigmaFinite g 1
  let := configLaw_sigmaFinite g n
  have hfiber : ∀ᵐ X ∂configLaw g n, ∀ᵐ Z ∂configLaw g 1,
      (inner ℂ (v.2 (Fin.castAdd n 0,c) (Fin.append Z X))
        (v.1 (Fin.append Z X))).im = 0 := by
    filter_upwards [labelled_slice_domain hv, scalarSlice_coe g 1 n v.1,
      scalarSlice_coe g 1 n (v.2 (Fin.castAdd n 0,c)), hscalar] with X hX h0 hd hz
    have hs : (jetSlice g 1 n v X).1 =ᵐ[configLaw g 1]
        fun Z => z X*(a X Z : ℂ) := Filter.EventuallyEq.trans h0 hz
    have hcur := real_rank_one_current hX (z X) (a X) hs (0,c)
    filter_upwards [hcur, h0, hd] with Z h1 h2 h3
    change (inner ℂ (scalarSlice g 1 n (v.2 (Fin.castAdd n 0,c)) X Z)
      (scalarSlice g 1 n v.1 X Z)).im = 0 at h1
    rwa [h2, h3] at h1
  have hint := (L2.integrable_inner (𝕜 := ℂ) (v.2 (Fin.castAdd n 0,c)) v.1).im
  have hi : Integrable (fun Z : Config 1 × Config n =>
      (inner ℂ (v.2 (Fin.castAdd n 0,c) (Fin.append Z.1 Z.2))
        (v.1 (Fin.append Z.1 Z.2))).im)
      ((configLaw g 1).prod (configLaw g n)) :=
    ((append_measurePreserving g 1 n).integrable_comp_emb
      (Fin.appendHomeomorph (X := Point) 1 n).measurableEmbedding).mpr hint
  rw [L2.inner_def]
  change RCLike.im (∫ Y, inner ℂ (v.2 (Fin.castAdd n 0,c) Y) (v.1 Y)
    ∂configLaw g (1+n)) = 0
  rw [← integral_im (L2.integrable_inner (𝕜 := ℂ)
    (v.2 (Fin.castAdd n 0,c)) v.1),
    ← (append_measurePreserving g 1 n).integral_comp
      (Fin.appendHomeomorph (X := Point) 1 n).measurableEmbedding]
  change (∫ Z : Config 1 × Config n,
    (inner ℂ (v.2 (Fin.castAdd n 0,c) (Fin.append Z.1 Z.2))
      (v.1 (Fin.append Z.1 Z.2))).im ∂(configLaw g 1).prod (configLaw g n)) = 0
  rw [integral_prod_symm _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hfiber] with X hX
  exact integral_eq_zero_of_ae hX

theorem current_of_add_eq {g : Geometry} {m n : ℕ} {r : ℝ}
    (h : m = 1+n) (v : Jet g m) (hv : v ∈ formDomain g r m univ false)
    (z : Config n → ℂ) (a : Config n → Config 1 → ℝ)
    (hscalar : ∀ᵐ X ∂configLaw g n, ∀ᵐ Z ∂configLaw g 1,
      v.1 (Fin.append Z X ∘ Fin.cast h) = z X*(a X Z : ℂ)) (c : Fin 3) :
    (inner ℂ (v.2 (Fin.cast h.symm (Fin.castAdd n 0),c)) v.1).im = 0 := by
  subst m
  simpa only [Fin.cast_refl, Function.comp_id, id_eq] using
    current_of_real_fibers v hv z a hscalar c

theorem append_one_cast (n : ℕ) (Z : Config 1) (X : Config n)
    (h : n+1 = 1+n) : Fin.append Z X ∘ Fin.cast h = Fin.cons (Z 0) X := by
  funext i
  refine Fin.cases ?_ (fun q => ?_) i
  · have he : Fin.cast h 0 = Fin.castAdd n (0 : Fin 1) := Fin.ext rfl
    simp only [Function.comp_apply, he, Fin.append_left, Fin.cons_zero]
  · have he : Fin.cast h q.succ = Fin.natAdd 1 q := Fin.ext (by simp; omega)
    simp only [Function.comp_apply, he, Fin.append_right, Fin.cons_succ]

theorem InsertionCurrentStatement_holds :
    SFLean.Full.Contrib.DEDUP07.InsertionCurrentStatement := by
  intro g _ r w n u v _ _ _ hv hrel c
  let := pointLaw_sigmaFinite g
  let := configLaw_sigmaFinite g 1
  let := configLaw_sigmaFinite g n
  have h : n+1 = 1+n := by omega
  have hcast : MeasurePreserving (fun Y : Config (1+n) => Y ∘ Fin.cast h)
      (configLaw g (1+n)) (configLaw g (n+1)) :=
    measurePreserving_piCongrLeft (fun _ : Fin (n+1) => pointLaw g) (finCongr h.symm)
  have hprod := (hcast.comp (append_measurePreserving g 1 n)).quasiMeasurePreserving.ae hrel
  have hfiber := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
  have hs : ∀ᵐ X ∂configLaw g n, ∀ᵐ Z ∂configLaw g 1,
      v.1 (Fin.append Z X ∘ Fin.cast h) =
        u.1 X * (normalizedOrbital g r w X (Z 0) : ℂ) := by
    filter_upwards [hfiber] with X hX
    filter_upwards [hX] with Z hZ
    change v.1 (Fin.append Z X ∘ Fin.cast h) =
      u.1 (Fin.tail (Fin.append Z X ∘ Fin.cast h)) *
        (normalizedOrbital g r w (Fin.tail (Fin.append Z X ∘ Fin.cast h))
          ((Fin.append Z X ∘ Fin.cast h) 0) : ℂ) at hZ
    simpa only [append_one_cast, Fin.tail_cons, Fin.cons_zero] using hZ
  have hc := current_of_add_eq h v hv u.1
    (fun X Z => normalizedOrbital g r w X (Z 0)) hs c
  have he : Fin.cast h.symm (Fin.castAdd n (0 : Fin 1)) = 0 := Fin.ext rfl
  simpa only [he] using hc

end SFLean.Full.W.DEDUP07
