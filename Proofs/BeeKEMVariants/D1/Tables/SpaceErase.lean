module

public import Proofs.BeeKEMVariants.D1.Tables.SpacePrefix

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space.Headers

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Traverse D1Access

variable {Q M z : ℕ} {α β : Type} {P : ℕ → Suite} {bits : ℕ → ℕ}

def trim (v : Entry Q M) : Entry Q M :=
  ⟨⟨v.frame.size,⟨v.frame.out.root,[],0⟩,v.frame.mark⟩,v.live,v.owner⟩

def compact (s : Site Q M α β) : Site Q M α β :=
  ⟨s.packets,s.entries.map (Option.map trim)⟩

theorem entry (s : Site Q M α β) (i : ℕ) :
    get (compact s).entries i = (get s.entries i).map trim := by
  simp only [D1Traverse.get,compact,Array.getElem?_map]
  cases s.entries[i]? <;> rfl

theorem reader (s : Site Q M α β) (id : Fin Q) (a : Variants.C1.Event (Fin M)) :
    (compact s).reader id a = s.reader id a := by
  funext i
  simp only [Site.reader,entry]
  cases get s.entries i <;> rfl

theorem render (s : Site Q M α β) (x : Fin M) (id : Fin Q)
    (a : Variants.C1.Event (Fin M)) (op : Operation Q) :
    (compact s).render x id a op = s.render x id a op := by
  cases op with
  | first births => rw [Site.render,reader,Site.render]
  | revise old c =>
    simp only [Site.render,Site.entry,entry]
    cases get s.entries old.val <;> rfl

def install (s : Site Q M α β) (x : Fin M) (p : Packet Q M α β) : Site Q M α β :=
  match s.render x p.id p.event p.op with
  | none => s
  | some head => s.commit p.id p.patch (trim ⟨head,p.event.row.isSome,p.event.author⟩)

theorem step (s : Site Q M α β) (x : Fin M) (p : Packet Q M α β) :
    install (compact s) x p = compact (s.applyOne x p) := by
  rw [install,render,Site.applyOne]
  cases s.render x p.id p.event p.op
  · rfl
  simp only [compact,Site.commit,Array.map_setIfInBounds,Option.map_some]

def push (s : Site Q M α β) (x : Fin M) (ps : List (Packet Q M α β)) :=
  ps.foldl (fun t p ↦ install t x p) s

theorem feed (s : Site Q M α β) (x : Fin M) (ps : List (Packet Q M α β)) :
    push (compact s) x ps = compact (s.feed x ps) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    change push (install (compact s) x p) x ps = compact ((s.applyOne x p).feed x ps)
    rw [step,ih]

theorem first (x : Fin M) (ps : List (Packet Q M α β)) :
    push (Site.start Q M α β) x ps = compact ((Site.start Q M α β).feed x ps) := by
  have empty : compact (Site.start Q M α β) = Site.start Q M α β := by
    simp [compact,Site.start]
  exact (congrArg (fun t ↦ push t x ps) empty.symm).trans (feed _ _ _)

theorem query (s : Site Q M (P z).PK (Bits (bits z))) (W : Wire P)
    (C : PPT.Local) (encode : (P z).SK → Word) (id : Fin Q)
    (w : Wallet Q (P z).SK) (k : ℕ) :
    (compact s).openAt (z := z) W C encode id w k = s.openAt (z := z) W C encode id w k := by
  simp only [Site.openAt,Site.entry,entry]
  cases get s.entries id.val <;> rfl

end BeeKEMVariants.Dynamic.Space.Headers
