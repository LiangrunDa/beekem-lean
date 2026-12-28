module

public import Proofs.BeeKEMVariants.D1.Stage.Prefix
public import Proofs.BeeKEMVariants.D1.Vault.Joint

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Controller Vault

abbrev Patch (P W : Type) := List (ℕ × Packet P W)
abbrev Held (S : Type) := List (ℕ × Option S)

structure Entry (M : ℕ) (P W : Type) where
  id : ℕ
  event : Variants.C1.Event (Fin M)
  past : View
  patch : Patch P W

structure Snapshot (M : ℕ) (P S W : Type) where
  seen : View
  count : ℕ
  history : List (Entry M P W)
  held : Held S

inductive Reply (M : ℕ) (P S W : Type) where
  | ready
  | denied
  | created (u : Fin M)
  | published (counter : ℕ) (item : Entry M P W)
  | delivered (j : ℕ)
  | snapshot (item : Snapshot M P S W)
  | read (reply : Option W)

structure Client (M : ℕ) (P S W A : Type) where
  init : A
  move : A → Command M
  react : A → Reply M P S W → A

structure Public (Q M : ℕ) (P W : Type) where
  idx : Index Q M
  messages : ℕ → Patch P W

structure App (Q M : ℕ) (P W A : Type) where
  data : Public Q M P W
  localState : A
  batch : Patch P W

variable {P S W A : Type}
    (c : Client M P S W A) (k : ℕ) (x : App Q M P W A)

def Public.init (anchor : Fin M) : Public Q M P W := ⟨.start _ anchor,fun _ ↦ []⟩

def Public.next (d : Public Q M P W) (q : Fin Q) (u : Command M) (w : Patch P W) :
    Public Q M P W where
  idx := d.idx.next q u
  messages := if (d.idx.event u).isSome then Function.update d.messages d.idx.state.hist.rank w
    else d.messages

def Public.fetch (d : Public Q M P W) (j : ℕ) : Entry M P W :=
  let g := d.idx.state.hist
  ⟨j,g.event j,g.dag.past j,d.messages j⟩

def Public.snapshot (d : Public Q M P W) (u : Fin M) (v : Held S) : Snapshot M P S W :=
  let s := d.idx.state.hist.inbox u
  ⟨s,d.idx.state.count u,((s.sort (· ≤ ·)).map d.fetch),v⟩

def response (d : Public Q M P W) (u : Command M) (w : Patch P W)
    (v : Held S) (y : Option W) : Reply M P S W :=
  let g := d.idx.state
  match d.idx.plan u with
  | .create x => .created x
  | .publish a =>
    .published (g.count a.author+1) ⟨g.hist.rank,a,g.hist.inbox a.author,w⟩
  | .receive _ j => .delivered j
  | .expose x => .snapshot (d.snapshot x v)
  | .ask .. => .read y
  | .deny =>
    match u with
    | .inr (.challenge ..) | .inr (.reveal ..) => .read none
    | _ => .denied

def command := c.move x.localState

def startApp (Q : ℕ) (anchor : Fin M) : App Q M P W A :=
  ⟨Public.init anchor,c.init,[]⟩

def accept : Bool :=
  (command c x).elim id (fun _ ↦ false) && Ledger.check x.data.idx.state k

def request (q : Fin Q) (o : ℕ) := x.data.idx.target q (command c x) o

def includePacket (q : Fin Q) (o : ℕ) (v : Packet P W) : Patch P W :=
  if x.data.idx.active q (command c x) o then (o,v)::x.batch else x.batch

def conclude (q : Fin Q) (batch : Patch P W) (held : Held S) (value : Option W) :
    App Q M P W A :=
  let u := command c x
  ⟨x.data.next q u batch, match u with
    | .inl _ => x.localState
    | .inr _ => c.react x.localState (response x.data u batch held value),[]⟩

def drawer {B : ℕ} (b : ℕ → Fin B) (xs : List ℕ) (next : Held S → A) : Script B S W A :=
  match xs with
  | [] => .done (next [])
  | j::tail => .expose (b j) fun y ↦ drawer b tail (fun rest ↦ next ((j,y)::rest))

def memberOf (c : Index Q M) (q : Fin Q) (j : ℕ) :=
  member M ((lookup c.sent j).getD q)

def sessionOf (c : Index Q M) (q : Fin Q) (j : ℕ) :=
  session M ((lookup c.sent j).getD q)

def finish (q : Fin Q) (batch : Patch P W) : Script (Q*(M+1)) S W (App Q M P W A) :=
  let s := x.data.idx
  let done := conclude c x q batch
  match s.plan (command c x) with
  | .expose a =>
    drawer (memberOf s q) (D1Recovery.ids s.state.hist a k) (fun held ↦ done held none)
  | .ask b j => .ask (sessionOf s q j) b fun value ↦ .done (done [] value)
  | _ => .done (done [] none)

def feed (q : Fin Q) (o : ℕ) (v : Packet P W) :
    Script (Q*(M+1)) S W (App Q M P W A) :=
  let w := includePacket c x q o v
  if o = M then finish c k x q w
  else .done { x with batch := w }

def unpack (a : Addr Q M) : Fin Q × Fin (M+1) := finProdFinEquiv.symm a

@[simp] theorem unpack_slot (q : Fin Q) (o : Fin (M+1)) : unpack (slot q o) = (q,o) :=
  finProdFinEquiv.symm_apply_apply _

def actor (Q : ℕ) (anchor : Fin M) : Vault.Actor (Q*(M+1)) P S W (App Q M P W A) where
  role := Birth.role
  init := startApp c Q anchor
  request i y := request c y (unpack i).1 (unpack i).2.val
  live _ y := y.data.idx.live (command c y)
  consume i y := feed c k y (unpack i).1 (unpack i).2.val
  accept := accept c k

def slots (Q M : ℕ) : Fin Q ↪ Addr Q M :=
  ⟨session M,fun _ _ h ↦ (slot_inj.mp h).1⟩

theorem covers (i : Addr Q M) (h : role i = .session) :
    ∃ q, slots Q M q = i := by
  obtain ⟨⟨q,o⟩,rfl⟩ := finProdFinEquiv.surjective i
  change role (slot q o) = _ at h
  simp only [role,slot_val,Nat.mul_add_mod_of_lt o.isLt] at h
  have : o.val = M := by split_ifs at h; assumption
  exact ⟨q,congrArg (slot q) (Fin.ext this.symm)⟩

end BeeKEMVariants.Dynamic.Stage
