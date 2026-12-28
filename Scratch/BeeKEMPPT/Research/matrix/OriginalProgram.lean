import Scratch.BeeKEMPPT.Research.matrix.OriginalBridge
import Scratch.BeeKEMPPT.Research.matrix.OriginalTables

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

abbrev Sender (P : Suite) (m : ℕ) := User m × Tree (User m) P
abbrev Saved (P : Suite) (m q h : ℕ) :=
  P.PK × Pairs P (Wide.count m q h) × Option (Sender P m)

variable {m q h : ℕ}
section
variable {P : Suite} {b N : ℕ}
    (I : Public.Inputs (User m) P) (k : ℕ) (i : Wide.Slot q)
    (t : ℕ → Bits b) (pad : Bits b) (out : Public.Root (User m) P → Bits b)

def inspect (s : Public.State (User m) P) (r : Request (User m)) : Option (Sender P m) :=
  match s.1,r with
  | some g, .update x =>
    if g.rank = i.val+1 ∧ ((g.tree x).key x).isSome then some (x,g.tree x) else none
  | _, _ => none

def seek (s : Public.State (User m) P) :
    Strategy (User m) (Controller.Reply b (Reply (User m) P)) → Option (Sender P m)
  | .stop _ => none
  | .ask r next =>
    match inspect i s r with
    | some p => some p
    | none =>
      let ans := I.plain k s r
      (Public.move i.val t pad pad out false r ans).bind fun b ↦
        seek ans.state (next b.2)

def ready (r : Pairs P N) (s : Public.State (User m) P) : Request (User m) → Bool
  | .compromise x => (I.retained s.1 k x).all fun p ↦ decide (p ∈ List.ofFn (pubs r))
  | _ => true

def finish (r : Pairs P N) (y : Bits b) (passed : Bool) (s : Public.State (User m) P) :
    Strategy (User m) (Controller.Reply b (Reply (User m) P)) → Option (Transcript (User m))
  | .stop v => if passed then some ⟨Public.graph s, [], v, false⟩ else none
  | .ask req next =>
    if ready I k r s req then
      let ans := I.plain k s req
      (Public.move i.val t pad y out passed req ans).bind fun b ↦
        (finish r y b.1 ans.state (next b.2)).map fun tr ↦ tr.record req ans
    else none
end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h)

def pre (Q : (P z).PK) (r : Pairs (P z) (Wide.count m q h)) :=
  let I := boardAt S z hh i w r (oldTable r) none
  let B := A (tags S z i w Q)
  seek I k i (Position.extend w.2 (S.pad z)) (S.pad z) (reply S z i w r)
    (none, ∅) (B (.inl (.ready I.initial)))

def choose (Q : (P z).PK) (r : Pairs (P z) (Wide.count m q h)) :
    Saved (P z) m q h × (Index m q h → Fin h) :=
  let x := pre S z hh A k i w Q r
  let v := match x with
    | none => fun _ ↦ ⟨0,hh⟩
    | some (owner,t) =>
      if ok : t.depth ≤ h then picks i r owner t hh ok else fun _ ↦ ⟨0,hh⟩
  ((Q,r,x),v)

def post (x : Saved (P z) m q h) (f : Fin h → (P z).PK) (p : (P z).PK)
    (C : Index m q h → (P z).CT) (y : Bits (bits z)) : Bool :=
  let Q := x.1
  let r := x.2.1
  match x.2.2 with
  | none => false
  | some (owner,t) =>
    if ok : t.depth ≤ h then
      let msg := rebuild r f p C t.depth (batch i r owner t ok)
      let I := boardAt S z hh i w r (overlay i r t.depth f p) (some msg)
      let B := A (tags S z i w Q)
      Wide.judge k (finish I k i (Position.extend w.2 (S.pad z)) (S.pad z)
        (reply S z i w r) r y false (none,∅) (B (.inl (.ready I.initial))))
    else false

def program : Scheme (P z) h m q (bits z) (Saved (P z) m q h) where
  plan := choose S z hh A k i w
  run x f p C y := if post S z hh A k i w x f p C y then 1 else 0

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
