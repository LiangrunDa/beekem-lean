module

public import Proofs.BeeKEM.Security.SelectLevels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (M : Profile m q)

def fromSlot (j : Slot q) (a : Address m q h) : Feed m q h :=
  if M.mark a then use j a else .inl a

def assign (j : Slot q) (s : Supply P m q h) : Names P m q h :=
  fun a ↦ Sum.elim s.1 (Sum.elim s.2.1 s.2.2) (fromSlot M j a)

def shared (i : Slot q) (l : Fin h) (r : Index m q h) : Bool :=
  decide (l.val < M.keep i) && M.mark ((code m q h).symm r)

def mixRow (i : Slot q) (before fresh : Row P m q h) : Row P m q h :=
  ((fresh.1.1,before.1.2),fun l ↦ ((fresh.2 l).1,fun r ↦
    if shared M i l r then (fresh.2 l).2 r else (before.2 l).2 r))

def refresh (i : Slot q) (s : Draw P m q h × Fresh P m q h) : Draw P m q h :=
  (assign M i (s.1.1,s.2.1),Function.update s.1.2 i (mixRow M i (s.1.2 i) s.2.2))

def world (K : Keys P) (i : Slot q) (x : Sample P n m q h) : Draw P m q h :=
  refresh M i (x.1.1.2.1.1,(parts K x).2)

def scene (K : Keys P) (i : Slot q) (x : Sample P n m q h) : Side P n m q h :=
  ((world M K i x,x.1.1.2.1.2),x.1.1.2.2)

def rebuild (i : Slot q) (side : Draw P m q h) (pool : Index m q h → P.PK)
    (vs : Fin h → Version P) : Table P m q h :=
  fun a ↦ Sum.elim (table side) (Sum.elim pool (fun l ↦ (vs l).focus)) (fromSlot M i a)

def localBox (tab : Table P m q h) (side : Draw P m q h) (j : Slot q)
    (l : Fin h) (r : Index m q h) :=
  let dst := (code m q h).symm r
  let p := (parentAt (root side j) (cells tab side j) l).2
  let key := P.share (tab (focus j l)) (side.1 dst).2
  P.enc key p (((side.2 j).2 l).2 r)

def projectBox (hh : 0 < h) (j : Slot q) (tab : Table P m q h) (side : Draw P m q h)
    (l : Fin h) (v : Version P) (p : P.PK) : Option (P.PK × P.CT) :=
  let r := route M hh j tab l p
  if l.val < M.keep j ∧ M.mark ((code m q h).symm r) = false then
    some (p,localBox tab side j l r)
  else v.boxes[r.val]?.map (fun b ↦ (p,b.2))

def project (hh : 0 < h) (j : Slot q) (tab : Table P m q h) (side : Draw P m q h)
    (l : Fin h) (ps : List P.PK) (v : Version P) : Version P :=
  { v with boxes := ps.filterMap (projectBox M hh j tab side l v) }

def packet (hh : 0 < h) (tab : Table P m q h) (side : Draw P m q h) (s : Slot q)
    (vs : Fin h → Version P) (u : User m) (t : Tree (User m) P) : Patch P :=
  ⟨tab (focus s ⟨0,hh⟩), (List.ofFn fun l : Fin h ↦
    project M hh s tab side l (targets tab s u t l) (vs l)).reverse⟩

def machine (hh : 0 < h) (tab : Table P m q h) (side : Draw P m q h)
    (rows : Slot q → Fin h → Version P) : Public.Inputs (User m) P where
  initial a := tab (init a)
  patch u op t :=
    let s := Repeated.slot q op
    packet M hh tab side s (rows s) u t
  compromise _ _ := []

def rest (fill : P.SK) (start : Nat) (tab : Table P m q h) (side : Draw P m q h)
    (s : Slot q) : Fin h → Version P :=
  emit fill (root side s) (allKeys tab) (cells tab side s)
    (if s.val < start then min h (M.keep s) else 0)

def stage (hh : 0 < h) (fill : P.SK) (x : Draw P m q h) (start : Nat) :
    Public.Inputs (User m) P :=
  machine M hh (table x) x (rest M fill start (table x) x)

def render (hh : 0 < h) (fill : P.SK) (i : Slot q) (pool : Index m q h → P.PK)
    (side : Draw P m q h) (vs : Fin h → Version P) : Public.Inputs (User m) P :=
  let tab := rebuild M i side pool vs
  machine M hh tab side fun s l ↦
    if s = i ∧ l.val < M.keep i then vs l else rest M fill i.val tab side s l

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
