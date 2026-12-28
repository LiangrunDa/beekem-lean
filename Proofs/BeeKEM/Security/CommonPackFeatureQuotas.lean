module

public import Proofs.BeeKEM.Security.CommonPackFeatureClip

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery

open Phase

namespace Quotas

variable {m q r : Nat}

def limited (R : Renew.Policy m) : Finset (User m) :=
  Finset.univ.filter fun x ↦ (R.allowance x).isSome

theorem mem_limited (R : Renew.Policy m) (x : User m) :
    x ∈ limited R ↔ ∃ v, R.allowance x = some v := by
  simp [limited,Option.isSome_iff_exists]

abbrev Entry (m q : Nat) := Option (User m × Fin (q+2))

def quota (a : Entry m q) (x : User m) : Option Nat :=
  match a with
  | none => none
  | some (u,v) => if x = u then some v.val else none

def lookup (f : Fin r → Entry m q) (x : User m) : Option Nat :=
  (List.finRange r).findSome? fun j ↦ quota (f j) x

theorem lookup_from {f : Fin r → Entry m q} {x : User m} {d : Nat}
    (hit : lookup f x = some d) : ∃ j, quota (f j) x = some d := by
  obtain ⟨_,j,_,_,yes,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact ⟨j,yes⟩

theorem lookup_eq (f : Fin r → Entry m q) (A : User m → Option Nat)
    (sound : ∀ j x d, quota (f j) x = some d → A x = some d)
    (complete : ∀ x d, A x = some d → ∃ j, quota (f j) x = some d) :
    lookup f = A := by
  funext x
  cases eq : lookup f x with
  | none =>
    cases h : A x with
    | none => rfl
    | some v =>
      obtain ⟨j,yes⟩ := complete x v h
      have miss := List.findSome?_eq_none_iff.mp eq j (List.mem_finRange j)
      cases yes.symm.trans miss
  | some d =>
    obtain ⟨j,mem⟩ := lookup_from eq
    exact (sound j x d mem).symm

theorem sparse (c : Nat) (f : Fin r → Entry m q) :
    (limited ⟨c,lookup f⟩).card ≤ r := by
  let seen (j : Fin r) := (f j).map Prod.fst
  refine le_trans ?_ (Finset.card_image_le (f := seen) (s := Finset.univ) |>.trans (by simp))
  apply Finset.card_le_card_of_injOn some _ (Option.some_injective _).injOn
  intro x mem
  obtain ⟨d,eq⟩ := (mem_limited _ _).mp mem
  obtain ⟨j,yes⟩ := lookup_from eq
  refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
  unfold quota at yes
  cases h : f j with
  | none => simp [h] at yes
  | some a =>
    have eq : x = a.1 := by
      by_contra ne
      simp [h,ne] at yes
    simp [seen,h,eq]

theorem list_of_limited (q : Nat) {R : Renew.Policy m} (few : (limited R).card ≤ r) :
    ∃ f : Fin r → Entry m q, lookup f = (clip q R).allowance := by
  let L := limited R
  let cap (x : User m) : Fin (q+2) := ⟨min ((R.allowance x).getD 0) (q+1),by omega⟩
  let f (j : Fin r) : Entry m q := if h : j.val < L.card then
    let x := (L.equivFin.symm ⟨j.val,h⟩).val
    some (x,cap x)
    else none
  refine ⟨f,lookup_eq f _ ?_ ?_⟩
  · intro j x d yes
    unfold f at yes
    split at yes
    · rename_i h
      let a := L.equivFin.symm ⟨j.val,h⟩
      obtain ⟨v,eq⟩ := (mem_limited R a.val).mp a.property
      change (if x = a.val then some (cap a.val).val else none) = some d at yes
      split at yes
      · rename_i e
        rw [e]
        simpa only [clip,cap,eq,Option.getD_some,Option.map_some] using yes
      contradiction
    contradiction
  intro x d yes
  obtain ⟨v,eq,rfl⟩ := Option.map_eq_some_iff.mp yes
  let a : L := ⟨x,(mem_limited R x).mpr ⟨v,eq⟩⟩
  refine ⟨Fin.castLE few (L.equivFin a),?_⟩
  simp [f,quota,(L.equivFin a).isLt,a,cap,eq]

end Quotas
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery
