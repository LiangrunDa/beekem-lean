module

public import Proofs.BeeKEM.PPT.Frontier.TreeDirect
public import Proofs.BeeKEM.PPT.Frontier.LedgerSize
public import Proofs.BeeKEM.PPT.Frontier.Issue

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

open Live.Wide.Select
open Select.Meter (input)

variable {Q h : Nat}

namespace MessageSize

theorem entry {x : Word} {xs : List Word} (mem : x ∈ xs) :
    x.length ≤ (encList encBits xs).length := by
  refine le_trans ?_ (length_encList_sublist encBits (List.singleton_sublist.mpr mem))
  change x.length ≤ (one x).length
  rw [size_one]
  omega

theorem field {n : Nat} (f : Fin n → Word) (i : Fin n) :
    (f i).length ≤ (arr f).length :=
  entry (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem book_short (W : Wire P) (z : Nat) (C : Wide.Meter.Cache (P z) M Q h)
    (N : Nat) (cap : (cacheCode W z C).length ≤ N) (a : Wide.Address M Q h) :
    (W.pk z (C.book a)).length ≤ N := by
  have key := field (fun i ↦ W.pk z (Wide.allKeys C.book i)) (Wide.code M Q h a)
  rw [Wide.allKeys, Equiv.symm_apply_apply] at key
  rw [cacheCode, size_pair, publicCode] at cap
  exact key.trans (by omega)

theorem row_short (W : Wire P) (z : Nat) (C : Wide.Meter.Cache (P z) M Q h)
    (N : Nat) (cap : (cacheCode W z C).length ≤ N) (s : Wide.Slot Q) (i : Fin h) :
    (versionCode W z (C.rows s i)).length ≤ N := by
  rw [cacheCode, size_pair] at cap
  refine (field (fun j ↦ versionCode W z (C.rows s j)) i).trans ?_
  exact (field (fun j ↦ pathCode W z (C.rows j)) s).trans (by omega)

section Origin

variable {D : Suite} {g : Public.Group (User M) D}
    {t : Tree (User M) D} {p : D.PK} {ok : D.PK → Prop}

theorem sibling (src : Provenance g.net g.seen t) (u : User M) (i : Nat) :
    Provenance g.net g.seen (siblingAt t u i) := by
  induction t with
  | node l r w il ir =>
    rw [siblingAt]
    split_ifs
    · exact src.1
    · exact ir src.2.1
    · exact src.2.1
    · exact il src.1
  | _ => trivial

theorem registered (initial : ok g.net.initial)
    (msgs : ∀ i ∈ g.seen, MsgKeys ok (g.net.msg i)) (src : Registered g.net g.seen p) :
    ok p := by
  obtain ⟨_, j, hj, eq⟩ := src
  cases j with
  | zero =>
    rw [Network.personal] at eq
    split at eq
    · cases eq
      exact initial
    · contradiction
  | succ i =>
    have hi := (issued_succ_iff.mp hj).1
    rw [Network.personal] at eq
    obtain ⟨⟨a,q⟩,fresh,e⟩ := Option.bind_eq_some_iff.mp eq
    split at e
    · cases e
      exact (msgs i hi).fresh fresh
    · contradiction

theorem resolve (initial : ok g.net.initial) (msgs : ∀ i ∈ g.seen, MsgKeys ok (g.net.msg i))
    (src : Provenance g.net g.seen t) (mem : p ∈ t.resolve) : ok p := by
  induction t with
  | leaf u q =>
    obtain rfl := List.mem_singleton.mp mem
    exact registered initial msgs src
  | node l r w il ir =>
    match w with
    | [v] =>
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨i, hi, hv⟩ := mem_broadcasts.mp (src.2.2 v (List.mem_singleton.mpr rfl))
      exact (msgs i hi).version hv
    | [] | _ :: _ :: _ =>
      rcases List.mem_append.mp mem with left | right
      · exact il src.1 left
      · exact ir src.2.1 right
  | _ => contradiction

end Origin

theorem target_short (W : Wire P) (z : Nat) (C : Wide.Meter.Cache (P z) M Q h)
    (N : Nat) (cap : (cacheCode W z C).length ≤ N) (g : Public.Group (User M) (P z))
    (u : User M) (initial : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i ∈ g.seen, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg i))
    (s : Wide.Slot Q) (i : Fin h) :
    ∀ p ∈ Wide.targets C.book s u (g.tree u) i, (W.pk z p).length ≤ N := by
  intro p hp
  rw [Wide.targets, Version.targets] at hp
  split at hp
  · obtain rfl := List.mem_singleton.mp hp
    exact book_short W z C N cap _
  · have src : Provenance g.net g.seen (g.tree u) := materialize_provenance (g.sub u)
    exact resolve initial msgs (sibling src u i.val) hp

end MessageSize

theorem initial_short (W : Wire P) (z : Nat) (R : Mask M Q) (fill : (P z).SK)
    (bk : Select.Book (P z)) (C : Wide.Meter.Cache (P z) M Q h) (hh : 0 < h)
    (N : Nat) (cap : (cacheCode W z C).length ≤ N) (x : User M) :
    (W.pk z ((input R fill bk C hh).initial x)).length ≤ N :=
  MessageSize.book_short W z C N cap (Wide.init x)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
