module

public import Proofs.BeeKEM.PPT.Frontier.ReplayGame
public import Proofs.BeeKEM.PPT.Frontier.Sessions

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private.Window
open Lottery.AddressSampler (rank)
variable {L w : Nat → Nat} {σ : Nat → Type}
    {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

open Pack (Input)
open Pack.Keyed (Policy)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Guarded (stagePlayer)

structure Inspector where
  start : (CellInput × Nat) × Nat → Bool
  decideRow : ((CellInput × Word) × Nat) × Nat → Bool
  valid : (CellInput × Word) × MaskCode → Bool
  pass : CellInput × Word → Bool
  startTime : ComputableInPolyTime start (encProd requestEncoding encUnary) encBool
  readTime : ComputableInPolyTime decideRow (encProd (encProd logEncoding encUnary) encUnary) encBool
  fitTime : ComputableInPolyTime valid (encProd logEncoding maskEncoding) encBool
  passTime : ComputableInPolyTime pass logEncoding encBool

structure Protocol extends Inspector where
  session : Session replayEncoding encBits

def Protocol.desk (u : Protocol) (a : Driver) : Desk where
  start := u.start
  decideRow := u.decideRow
  valid := u.valid
  pass := u.pass
  replay := u.session.apply a

theorem Protocol.time (u : Protocol) {a : Driver} (fast : a.Time) : (u.desk a).Time :=
  ⟨u.startTime,u.readTime,u.fitTime,u.passTime,u.session.poly a fast⟩

structure Format (P : Nat → Suite) (bits m : Nat → Nat) where
  host : ∀ z, Public.State (User (m z)) (P z) → Nat → List (Query (User (m z))) → Bool → Word
  request : ∀ z, Request (User (m z)) → Word
  response : ∀ z, Option (Phase.Answer (User (m z)) (P z) (bits z)) → Word
  ready : ∀ z, Nat → Word → Word → Option (Phase.Answer (User (m z)) (P z) (bits z)) → Word
  report : ∀ z, Transcript (User (m z)) → Word

namespace Ticket

variable (t : Ticket m q r L) (S : Setup P bits) (c : Bool)
    (f : MapKey (P t.z) (bits t.z)) (π : t.PolicyCode P bits σ) (v : t.Scene P bits)
    (R : Mask (m t.z) (q t.z)) (W : Wire P) (fmt : Format P bits m)

def gameTrial (user : Option (Nat × σ t.z) → Word) : Trial Word where
  U := User (m t.z)
  Ω := Unit
  S := Public.State (User (m t.z)) (P t.z)
  R := Option (Phase.Answer (User (m t.z)) (P t.z) (bits t.z))
  σ := Option (Nat × σ t.z)
  game := t.trialGame S f v R
  player := t.runActor c π v
  window := t.k
  flags := fun _ ↦ false
  seed := ()
  host := fmt.host t.z
  user := user
  request := fmt.request t.z
  response := fmt.response t.z
  ready := fmt.ready t.z t.k (toss t.a) (publicCode W t.z v.tags)
  score := fmt.report t.z

def ValidSteps (run : Session replayEncoding encBits) (a : Driver) (src : Word)
    (user : Option (Nat × σ t.z) → Word) : Prop :=
  let e := t.gameTrial S c f π v R W fmt user
  let x := (t.input src,maskBits R)
  run.system.count x = q t.z + 1 ∧ e.Faithful a run.system x ∧
    e.Fits replayEncoding x run.c run.d (q t.z+1)

def Inspects (u : Inspector) (H : Book m q L w) (src : Word)
    (log : Transcript (User (m t.z))) : Prop :=
  let x := t.input src
  let record := fmt.report t.z log
  (∀ (l : Fin (L t.z)) (s : Wide.Slot (q t.z)),
    u.decideRow (((x,record),l.val),s.val) = (t.rule H).read l s (Pack.throughRow s log.log)) ∧
  (∀ N : Mask (m t.z) (q t.z),
    u.valid ((x,record),maskBits N) = true ↔ ValidMask (Common.all (m t.z)) t.k log N) ∧
  (u.pass (x,record) = true ↔ Desk.Accepted c t.k log)

structure Implements (u : Protocol) (a : Driver) (H : Book m q L w) (src : Word) : Prop where
  initial : ∀ (l : Fin (L t.z)) (x : User (m t.z)),
    u.start ((t.input src,l.val),x.val) = (t.rule H).initial l x
  steps : ∀ N, ∃ user, t.ValidSteps S c f π v N W fmt u.session a src user
  output : ∀ N, t.Inspects c fmt u.toInspector H src (t.report S c f π v N)

variable {t S c f π v R W fmt} {a : Driver} {u : Protocol} {src : Word}
    {user : Option (Nat × σ t.z) → Word} {run : Session replayEncoding encBits}

theorem ValidSteps.result (ok : t.ValidSteps S c f π v R W fmt run a src user) :
    run.apply a (t.input src,maskBits R) = fmt.report t.z (t.report S c f π v R) := by
  obtain ⟨n,faith,size⟩ := ok
  change run.system.count (t.input src,maskBits R) = q t.z + 1 at n
  have le := size
  rw [← n] at le
  have eq := faith.run le
  rw [n] at eq
  exact eq

theorem Implements.runs (ok : t.Implements S c f π v W fmt u a H src) :
    t.Runs (u.desk a) H S c f π v src := by
  refine ⟨ok.initial,fun N ↦ ?_⟩
  obtain ⟨user,steps⟩ := ok.steps N
  simp only [ReadsLog,Protocol.desk,steps.result]
  exact ok.output N

end Ticket

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
