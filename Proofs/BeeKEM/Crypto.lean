module

public import Mathlib.Data.List.Basic

@[expose] public section

namespace Proofs.BeeKEM

structure Suite where
  PK : Type
  SK : Type
  DK : Type
  CT : Type
  Coins : Type
  eqPK : DecidableEq PK
  share : PK → SK → DK
  enc : DK → SK → Coins → CT
  dec : DK → CT → Option SK

attribute [instance] Suite.eqPK

variable {P : Suite}

structure Keys (P : Suite) where
  sk : P.PK → P.SK
  symmetry : ∀ a b, P.share b (sk a) = P.share a (sk b)

structure Trial (P : Suite) where
  key : P.DK
  msg : P.SK
  coins : P.Coins

def Trial.ok (e : Trial P) : Prop :=
  P.dec e.key (P.enc e.key e.msg e.coins) = some e.msg

structure Version (P : Suite) where
  pk : P.PK
  focus : P.PK
  boxes : List (P.PK × P.CT)

namespace Version

def lookup (p : P.PK) : List (P.PK × P.CT) → Option P.CT
  | [] => none
  | (q, c) :: xs => if p = q then some c else lookup p xs

def unlock (v : Version P) (p : P.PK) (s : P.SK) : Option P.SK :=
  if p = v.focus then
    v.boxes.head?.bind fun b ↦ P.dec (P.share b.1 s) b.2
  else
    (lookup p v.boxes).bind (P.dec (P.share v.focus s))

def targets (dummy : P.PK) (peers : List P.PK) : List P.PK :=
  if peers.isEmpty then [dummy] else peers

theorem mem_targets {q : P.PK} {qs : List P.PK} (d : P.PK) (h : q ∈ qs) :
    q ∈ targets d qs := by
  cases qs <;> simp_all [targets]

def wrap (a : P.PK) (sa : P.SK) (b : P.PK) (sb : P.SK) (qs : List P.PK)
    (r : P.PK → P.Coins) : Version P :=
  ⟨b, a, qs.map fun q ↦ (q, P.enc (P.share q sa) sb (r q))⟩

def trials (sa sb : P.SK) (qs : List P.PK) (r : P.PK → P.Coins) : List (Trial P) :=
  qs.map fun q ↦ ⟨P.share q sa, sb, r q⟩

theorem lookup_map (q : P.PK) (qs : List P.PK) (f : P.PK → P.CT) (h : q ∈ qs) :
    lookup q (qs.map fun p ↦ (p, f p)) = some (f q) := by
  induction qs with
  | nil => cases h
  | cons p ps ih =>
    by_cases he : q = p
    · simp [lookup, he]
    · simp [lookup, he, ih (by simpa [he] using h)]

theorem unlock_wrap (K : Keys P) (a b d : P.PK) (qs : List P.PK) (r : P.PK → P.Coins)
    (ok : ∀ e ∈ trials (P := P) (K.sk a) (K.sk b) (targets d qs) r, e.ok)
    (p : P.PK) (hp : p = a ∨ p ∈ qs) :
    (wrap a (K.sk a) b (K.sk b) (targets d qs) r).unlock p (K.sk p) = some (K.sk b) := by
  have right (q : P.PK) (hq : q ∈ targets d qs) :
      P.dec (P.share q (K.sk a)) (P.enc (P.share q (K.sk a)) (K.sk b) (r q)) =
        some (K.sk b) :=
    ok _ (List.mem_map_of_mem (f := fun q ↦
      (⟨P.share q (K.sk a), K.sk b, r q⟩ : Trial P)) hq)
  by_cases he : p = a
  · subst p
    cases qs with
    | nil => simpa [unlock, wrap, targets] using right d (by simp [targets])
    | cons q qs => simpa [unlock, wrap, targets] using right q (by simp [targets])
  · have hm := mem_targets d (hp.resolve_left he)
    have hl := lookup_map (P := P) p (targets d qs)
      (fun q ↦ P.enc (P.share q (K.sk a)) (K.sk b) (r q)) hm
    simp only [unlock, wrap, ite_eq_right he, hl, Option.bind_some]
    rw [K.symmetry p a]
    exact right _ hm

end Version
end Proofs.BeeKEM
