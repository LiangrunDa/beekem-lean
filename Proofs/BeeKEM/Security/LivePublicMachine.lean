module

public import Proofs.BeeKEM.Security.LivePublicState
public import Proofs.BeeKEM.Security.ControllerTree

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open IdealSecret

variable {U : Type} {P : Suite} {n : Nat} {T : Type}

abbrev Response (U : Type) (P : Suite) := Reply U P ⊕ Option (Root U P)

abbrev Change (U : Type) (P : Suite) := Answer (Option (Group U P)) (Reply U P)

abbrev Frame (U : Type) (P : Suite) := Answer (State U P) (Response U P)

variable [DecidableEq U]

def denied (s : Option (Group U P)) : Change U P := ⟨s, .denied, 0, ∅, false⟩

namespace Group

variable (g : Group U P)

def issue (u : U) (m : Message U P) : Change U P :=
  let next := g.publish u m
  ⟨some next, .published (g.count u + 1) (next.entry g.rank), g.rank, next.seen, false⟩

def deliver (u : U) (c : Nat) (x : U) : Change U P :=
  match g.index u c with
  | none => denied (some g)
  | some i =>
    if hi : i ∈ g.seen then
      if g.ready x i then
        let next := g.receive x i hi
        ⟨some next, .delivered i, i, next.inbox x, false⟩
      else denied (some g)
    else denied (some g)

end Group

def read (s : State U P) (u : U) (c : Nat) : Option (Root U P) :=
  if (u, c) ∈ s.2 then none else s.1.bind fun g ↦ g.root u c

def fetch (s : State U P) (u : U) (c : Nat) : Frame U P :=
  let y := read s u c
  let used := if y.isSome then insert (u, c) s.2 else s.2
  let op := (s.1.bind fun g ↦ g.index u c).getD 0
  ⟨(s.1, used), .inr y, op, s.1.elim ∅ Group.seen, false⟩

namespace Inputs

variable (I : Inputs U P)

def retained (s : Option (Group U P)) (k : Nat) (u : U) : List P.PK :=
  let pending := [I.initial u].take k
  match s with
  | none => pending
  | some g =>
    if g.net.issued (g.inbox u) u = ∅ then pending
    else g.net.archive (g.inbox u) u (.last k)

def snapshot (s : Option (Group U P)) (k : Nat) (u : U) : Snapshot U P where
  seen := s.elim ∅ fun g ↦ g.inbox u
  count := s.elim 0 fun g ↦ g.count u
  publicTree := s.bind fun g ↦
    if g.net.issued (g.inbox u) u = ∅ then none else some (g.tree u)
  messages := s.elim [] fun g ↦ g.history u
  held := I.compromise u (I.retained s k u)

def process (k : Nat) : Option (Group U P) → Request U → Change U P
  | s, .compromise u =>
    ⟨s, .snapshot (I.snapshot s k u), 0, s.elim ∅ fun g ↦ g.inbox u, false⟩
  | none, .create u [] =>
    ⟨some (Group.create u (I.initial u)), .created u (I.initial u), 0, ∅, false⟩
  | some g, .add u x =>
    if ((g.tree u).key u).isSome && ((g.tree u).key x).isNone then
      g.issue u (.add x (I.initial x))
    else denied (some g)
  | some g, .remove u x =>
    if ((g.tree u).key u).isSome && ((g.tree u).key x).isSome && decide (u ≠ x) then
      g.issue u (.remove x ((g.tree u).direct x))
    else denied (some g)
  | some g, .update u =>
    if ((g.tree u).key u).isSome then
      g.issue u (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u))
    else denied (some g)
  | some g, .deliver u c x => g.deliver u c x
  | s, _ => denied s

def plain (k : Nat) (s : State U P) : Request U → Frame U P
  | .challenge u c | .reveal u c => fetch s u c
  | r =>
    let a := I.process k s.1 r
    ⟨(a.state, s.2), .inl a.reply, a.op, a.seen, false⟩

end Inputs

inductive Program (U : Type) (P : Suite) (n : Nat) (T : Type) where
  | stop (result : T)
  | reveal (whereAt : Root U P) (next : Bits n → Program U P n T)
  | ask (whereAt : Root U P) (ord : Nat) (next : Bits n → Program U P n T)

def Program.fill (out : Root U P → Bits n) : Program U P n T → ReadTree (Bits n) T
  | .stop result => .stop result
  | .reveal p next => .reveal (p.op - 1) (out p) fun z ↦ fill out (next z)
  | .ask p j next => .ask (p.op - 1) j (out p) fun z ↦ fill out (next z)

def reading (r : Request U) (j : Nat) (a : Frame U P)
    (go : Controller.Reply n (Reply U P) → Program U P n T) : Program U P n T :=
  match a.reply with
  | .inl reply => go (.inl reply)
  | .inr none => go (.inr none)
  | .inr (some p) =>
    match r with
    | .challenge .. => .ask p j (fun z ↦ go (.inr (some z)))
    | _ => .reveal p (fun z ↦ go (.inr (some z)))

namespace Inputs

variable (I : Inputs U P)

def script (k : Nat) (s : State U P) (j : Nat) (save : Transcript U → T) :
    Strategy U (Controller.Reply n (Reply U P)) → Program U P n T
  | .stop b => .stop (save ⟨graph s, [], b, false⟩)
  | .ask r next =>
    let a := I.plain k s r
    reading r j a fun z ↦
      script k a.state (j + r.cost) (fun t ↦ save (t.record r a)) (next z)

def tree (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat) :
    Program U P n (Transcript U) :=
  I.script k (none, ∅) 0 id (A (.inl (.ready I.initial)))

end Inputs
end Proofs.BeeKEM.Security.Live.Public
