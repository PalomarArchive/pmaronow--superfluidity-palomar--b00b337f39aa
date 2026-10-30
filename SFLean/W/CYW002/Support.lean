module

public import SFLean.Full.Cycles.CountingNodes
public import SFLean.Full.Cycles.GeometryEasy

@[expose] public section

noncomputable section
namespace SFLean.Full.W.CYW002
open SFLean.Full.Cycles

def orbitRestriction {N : ℕ} (π : Equiv.Perm (Fin N)) (i : Fin N) :
    SingleCycle (orbit π i) :=
  ⟨π.subtypePerm (fun j => by simp [mem_orbit]), fun j k =>
    Equiv.Perm.sameCycle_subtypePerm.mpr
      (((mem_orbit π i j).mp j.property).symm.trans ((mem_orbit π i k).mp k.property))⟩

def encode {N m : ℕ} (p : MarkedCycle N m) : SupportedData N m :=
  ⟨⟨orbit p.val.1 p.val.2, p.property.2⟩,
    orbitRestriction p.val.1 p.val.2, remainderPermutation p⟩

def complementOrder {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m) :
    Fin (N - m) ≃ ↥Sᶜ :=
  (Sᶜ.orderIsoOfFin (by rw [Finset.card_compl, hS]; simp)).toEquiv

def glue {N : ℕ} (S : Finset (Fin N)) (a : Equiv.Perm S)
    (b : Equiv.Perm ↥Sᶜ) : Equiv.Perm (Fin N) :=
  Equiv.Perm.ofSubtype a * Equiv.Perm.ofSubtype b

theorem glue_apply_mem {N : ℕ} (S : Finset (Fin N)) (a : Equiv.Perm S)
    (b : Equiv.Perm ↥Sᶜ) (x : S) : glue S a b x = a x := by
  simp only [glue, Equiv.Perm.mul_apply]
  rw [Equiv.Perm.ofSubtype_apply_of_not_mem b (by simp)]
  exact Equiv.Perm.ofSubtype_apply_coe a x

theorem glue_apply_compl {N : ℕ} (S : Finset (Fin N)) (a : Equiv.Perm S)
    (b : Equiv.Perm ↥Sᶜ) (x : ↥Sᶜ) : glue S a b x = b x := by
  simp only [glue, Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_coe]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem a (Finset.mem_compl.mp (b x).property)

theorem glue_invariant {N : ℕ} (S : Finset (Fin N)) (a : Equiv.Perm S)
    (b : Equiv.Perm ↥Sᶜ) : ∀ x, glue S a b x ∈ S ↔ x ∈ S := by
  intro x
  by_cases hx : x ∈ S
  · rw [glue_apply_mem S a b ⟨x, hx⟩]
    exact iff_of_true (a ⟨x, hx⟩).property hx
  · rw [glue_apply_compl S a b ⟨x, Finset.mem_compl.mpr hx⟩]
    exact iff_of_false (Finset.mem_compl.mp (b ⟨x, Finset.mem_compl.mpr hx⟩).property) hx

theorem glue_restriction {N : ℕ} (S : Finset (Fin N)) (a : Equiv.Perm S)
    (b : Equiv.Perm ↥Sᶜ) :
    (glue S a b).subtypePerm (glue_invariant S a b) = a := by
  apply Equiv.ext
  intro x
  exact Subtype.ext (glue_apply_mem S a b x)

theorem sameCycle_mem {N : ℕ} {S : Finset (Fin N)} {π : Equiv.Perm (Fin N)}
    (h : ∀ x, π x ∈ S ↔ x ∈ S) {i j : Fin N} (hi : i ∈ S)
    (hij : π.SameCycle i j) : j ∈ S := by
  rcases hij with ⟨n, rfl⟩
  have hn := ((π.subtypePerm h ^ n) ⟨i, hi⟩).property
  simpa only [Equiv.Perm.subtypePerm_zpow, Equiv.Perm.subtypePerm_apply] using hn

theorem glue_orbit {N : ℕ} (S : Finset (Fin N)) (a : SingleCycle S)
    (b : Equiv.Perm ↥Sᶜ) (i : Fin N) (hi : i ∈ S) :
    orbit (glue S a.val b) i = S := by
  ext j
  rw [mem_orbit]
  constructor
  · exact sameCycle_mem (glue_invariant S a.val b) hi
  · intro hj
    have h := a.property ⟨i, hi⟩ ⟨j, hj⟩
    rw [← glue_restriction S a.val b] at h
    exact Equiv.Perm.sameCycle_subtypePerm.mp h

def rebuild {N m : ℕ} (d : SupportedData N m) : Equiv.Perm (Fin N) :=
  glue d.1.val d.2.1.val ((complementOrder d.1.val d.1.property).permCongr d.2.2)

theorem rebuild_encode {N m : ℕ} (p : MarkedCycle N m) :
    rebuild (encode p) = p.val.1 := by
  rcases p with ⟨⟨π, i⟩, hroot, hlen⟩
  subst m
  change glue (orbit π i) (orbitRestriction π i).val
    ((complementLabels π i).permCongr (complementPermutation π i)) = π
  have hb : (complementLabels π i).permCongr (complementPermutation π i) =
      π.subtypePerm (p := fun j => j ∈ (orbit π i)ᶜ) (fun j => by
        simp only [Finset.mem_compl, mem_orbit]
        exact not_congr Equiv.Perm.sameCycle_apply_right) := by
    apply Equiv.ext
    intro x
    simp [complementPermutation]
  rw [hb]
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ orbit π i
  · exact glue_apply_mem _ _ _ ⟨x, hx⟩
  · exact glue_apply_compl _ _ _ ⟨x, Finset.mem_compl.mpr hx⟩

theorem encode_injective {N m : ℕ} : Function.Injective (@encode N m) := by
  intro p q h
  have hπ : p.val.1 = q.val.1 :=
    (rebuild_encode p).symm.trans ((congrArg rebuild h).trans (rebuild_encode q))
  have hS := congrArg (fun d : SupportedData N m => d.1.val) h
  rcases p with ⟨⟨π, i⟩, hi, hlen⟩
  rcases q with ⟨⟨τ, j⟩, hj, hlen'⟩
  change π = τ at hπ
  subst τ
  change orbit π i = orbit π j at hS
  have hij : π.SameCycle i j := (mem_orbit π i j).mp (by
    rw [hS]
    exact (mem_orbit π j j).mpr (Equiv.Perm.SameCycle.refl π j))
  have he : i = j := le_antisymm ((mem_roots π i).mp hi j hij)
    ((mem_roots π j).mp hj i hij.symm)
  subst j
  rfl

theorem rebuild_ext {N m : ℕ} {d e : SupportedData N m}
    (hS : d.1 = e.1) (h : rebuild d = rebuild e) : d = e := by
  rcases d with ⟨S, a, r⟩
  rcases e with ⟨T, b, s⟩
  change S = T at hS
  subst T
  apply congrArg (fun x : SingleCycle S.val × Equiv.Perm (Fin (N - m)) =>
    (⟨S, x⟩ : SupportedData N m))
  apply Prod.ext
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    apply Subtype.ext
    have hx := Equiv.congr_fun h x.val
    change glue S.val a.val _ x = glue S.val b.val _ x at hx
    rw [glue_apply_mem, glue_apply_mem] at hx
    exact hx
  · apply Equiv.ext
    intro j
    let c := complementOrder S.val S.property
    have hx := Equiv.congr_fun h (c j).val
    change glue S.val a.val (c.permCongr r) (c j) =
      glue S.val b.val (c.permCongr s) (c j) at hx
    rw [glue_apply_compl, glue_apply_compl] at hx
    apply c.injective
    apply Subtype.ext
    simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using hx

theorem encode_surjective {N m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (@encode N m) := by
  intro d
  have hne : d.1.val.Nonempty := Finset.card_pos.mp (by rw [d.1.property]; exact hm)
  let i := d.1.val.min' hne
  have hi : i ∈ d.1.val := Finset.min'_mem _ hne
  let π := rebuild d
  have hOrbit : orbit π i = d.1.val :=
    glue_orbit d.1.val d.2.1 _ i hi
  have hroot : i ∈ roots π := (mem_roots π i).mpr (by
    intro j hj
    apply Finset.min'_le d.1.val j
    rw [← hOrbit]
    exact (mem_orbit π i j).mpr hj)
  have hlen : cycleLength π i = m :=
    (congrArg Finset.card hOrbit).trans d.1.property
  let p : MarkedCycle N m := ⟨(π, i), hroot, hlen⟩
  refine ⟨p, rebuild_ext ?_ (rebuild_encode p)⟩
  exact Subtype.ext hOrbit

theorem MarkedSupportEquivalenceStatement_holds :
    SFLean.Full.Cycles.MarkedSupportEquivalenceStatement := by
  intro _ho _hr N m hm _hmN
  refine ⟨Equiv.ofBijective encode ⟨encode_injective, encode_surjective hm⟩, ?_⟩
  intro p
  rfl

end SFLean.Full.W.CYW002
