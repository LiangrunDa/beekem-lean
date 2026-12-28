module

public import Proofs.BeeKEM.PPT.Frontier.Client

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

structure HostCode (P : Nat → Suite) (m : Nat → Nat) where
  host : ∀ z, Public.State (User (m z)) (P z) → Nat → List (Query (User (m z))) → Bool → Word
  report : ∀ z, Transcript (User (m z)) → Word

def HostCode.format (v : HostCode P m) (ch : Channel P bits m) (q : Nat → Nat) (flex : Bool) :
    Format P bits m where
  host := v.host
  request := ch.request
  response z := maybeCode (ch.response z)
  ready z k tape tags
    | some y => readyInput (q z+1) k (ch.initial z tape (if flex then tags else []) y)
    | none => []
  report := v.report

section Host

variable {X Y R : Type} (G : Game X Unit Y R) (k : Nat)

def hostCall (s : Y) (r : Request X) : Answer Y R :=
  G.call k () s r (if r.cost = 0 then none else some false)

inductive HostReached : Y → Nat → List (Query X) → Bool → Prop
  | start : HostReached (G.init k ()).1 0 [] false
  | after {s i log win} (prior : HostReached s i log win) (r : Request X) :
      HostReached (hostCall G k s r).state (i + r.cost)
        (log ++ [r.record (hostCall G k s r)]) (win || (hostCall G k s r).autoWin)

theorem host_reached {τ : Type} (A : Actor X R τ) (d : Nat) :
    let s := (Interaction.step G A k (fun _ ↦ false) ())^[d] (Interaction.boot G A k ())
    HostReached G k s.st s.counter s.log s.autoWin := by
  induction d with
  | zero => exact .start
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    generalize (Interaction.step G A k (fun _ ↦ false) ())^[d] (Interaction.boot G A k ()) = t at *
    cases move : (A.move t.actor).value with
    | inl b =>
      rw [Interaction.step_of_stop G A _ _ _ move]
      exact ih
    | inr r =>
      simp only [Interaction.step, move]
      exact .after ih r

end Host

def replaySize (x : ReplayInput) : Nat := (replayEncoding x).length

structure Server where
  system : Service ReplayInput Word
  time : system.Time replayEncoding encBits
  space : Nat → Nat
  poly : PolynomiallyBounded space

namespace Ticket

variable (t : Ticket m q r L) (S : Setup P bits) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (R : Mask (m t.z) (q t.z)) (W : Wire P)
    (fmt : Format P bits m) (src : Word)

def replay := (t.input src, maskBits R)

def reached := HostReached (t.trialGame S f v R) t.k

def serve := hostCall (t.trialGame S f v R) t.k

structure Serves (u : Server) : Prop where
  count : u.system.count (t.replay R src) = q t.z + 1
  start : u.system.start (t.replay R src) =
    (fmt.host t.z ((t.trialGame S f v R).init t.k ()).1 0 [] false,
      fmt.ready t.z t.k (toss t.a) (publicCode W t.z v.tags)
        ((t.trialGame S f v R).init t.k ()).2)
  call : ∀ s i log win, t.reached S f v R s i log win → log.length < q t.z + 1 → ∀ req,
    let a := t.serve S f v R s req
    u.system.call ((t.replay R src, fmt.host t.z s i log win), fmt.request t.z req) =
      (fmt.host t.z a.state (i + req.cost) (log ++ [req.record a]) (win || a.autoWin),
        fmt.response t.z a.reply)
  emit : ∀ s i log win, t.reached S f v R s i log win → log.length ≤ q t.z + 1 → ∀ guess,
    u.system.emit ((t.replay R src, fmt.host t.z s i log win), guess) =
      fmt.report t.z ⟨Public.graph s, log, guess, win⟩
  size : ∀ s i log win, t.reached S f v R s i log win → log.length ≤ q t.z + 1 →
    (fmt.host t.z s i log win).length ≤ u.space (replaySize (t.replay R src))

structure Audits (c : Bool) (u : Inspector) (H : Book m q L w) : Prop where
  initial : ∀ (l : Fin (L t.z)) (x : User (m t.z)),
    u.start ((t.input src,l.val),x.val) = (t.rule H).initial l x
  output : ∀ N s i log win, t.reached S f v N s i log win → log.length ≤ q t.z + 1 → ∀ guess,
    t.Inspects c fmt u H src ⟨Public.graph s, log, guess, win⟩

end Ticket

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
