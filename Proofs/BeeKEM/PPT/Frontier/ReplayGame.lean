module

public import Proofs.BeeKEM.PPT.Frontier.Tickets
public import Proofs.BeeKEM.PPT.Mode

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

namespace Ticket
variable (t : Ticket m q r L)

abbrev PolicyCode (P : Nat → Suite) (bits : Nat → Nat) (σ : Nat → Type) :=
  Actor.Tagged (P t.z) (m t.z) (bits t.z) (q t.z) (σ t.z)

def original (B : Nat → Phase.Private.Original P bits m σ r) : t.PolicyCode P bits σ :=
  Actor.fixed (q t.z) (Phase.Private.fix (B (clipped q t.z t.k)) t.a.val t.z)

def tagged (U : Nat → Phase.Private.Tagged P bits m q σ r) : t.PolicyCode P bits σ :=
  Phase.Private.fix (U (clipped q t.z t.k)) t.a.val t.z

theorem stage_original (B : Nat → Phase.Private.Original P bits m σ r) (c : Bool) :
    stagePlayer c t.k (t.original B) = rawTestPlayer q B c t.z t.k t.a.val := by
  cases c <;> rfl

theorem stage_tagged (U : Nat → Phase.Private.Tagged P bits m q σ r) (c : Bool) :
    stagePlayer c t.k (t.tagged U) = flexTestPlayer U c t.z t.k t.a.val := by
  cases c <;> rfl

def rule (H : Book m q L w) :=
  Phase.Traffic.Guard.program (H.rows t.a.val t.z (clipped q t.z t.k))
    (H.field t.a.val t.z (clipped q t.z t.k))

def trialGame (S : Setup P bits) (f : MapKey (P t.z) (bits t.z)) (v : t.Scene P bits)
    (R : Mask (m t.z) (q t.z)) :=
  Guarded.game R (Varying.positive q t.z) f (S.fill t.z) (S.pad t.z) t.j t.b v

def runActor (c : Bool) (π : t.PolicyCode P bits σ) (v : t.Scene P bits) :=
  Guarded.player ((Guarded.chooseMode c π) v.tags).value

def report (S : Setup P bits) (c : Bool) (f : MapKey (P t.z) (bits t.z))
    (π : t.PolicyCode P bits σ) (v : t.Scene P bits) (R : Mask (m t.z) (q t.z)) :=
  (t.trialGame S f v R).run ((t.runActor c π v).player (q t.z+1)) t.k (fun _ ↦ false) ()

theorem transcript_eq (S : Setup P bits) (c : Bool) (f : MapKey (P t.z) (bits t.z))
    (π : t.PolicyCode P bits σ) (v : t.Scene P bits) (R : Mask (m t.z) (q t.z)) :
    Pack.transcript R (Varying.positive q t.z) f (S.fill t.z) t.k (stagePlayer c t.k π)
      (S.pad t.z) t.j t.b v = Guarded.checked c t.k (t.report S c f π v R) :=
  (Guarded.stage_run c R (Varying.positive q t.z) f (S.fill t.z) t.k π (S.pad t.z) t.j t.b v).symm

def ReadsLog (d : Desk) (H : Book m q L w) (c : Bool) (src : Word)
    (R : Mask (m t.z) (q t.z)) (log : Transcript (User (m t.z))) : Prop :=
  let x := t.input src
  let record := d.replay (x,maskBits R)
  (∀ (l : Fin (L t.z)) (s : Wide.Slot (q t.z)),
    d.decideRow (((x,record),l.val),s.val) =
      (t.rule H).read l s (Pack.throughRow s log.log)) ∧
  (∀ N : Mask (m t.z) (q t.z),
    d.valid ((x,record),maskBits N) = true ↔ ValidMask (Common.all (m t.z)) t.k log N) ∧
  (d.pass (x,record) = true ↔ Desk.Accepted c t.k log)

structure Runs (d : Desk) (H : Book m q L w) (S : Setup P bits) (c : Bool)
    (f : MapKey (P t.z) (bits t.z)) (π : t.PolicyCode P bits σ)
    (v : t.Scene P bits) (src : Word) : Prop where
  initial : ∀ (l : Fin (L t.z)) (u : User (m t.z)),
    d.start ((t.input src,l.val),u.val) = (t.rule H).initial l u
  trace : ∀ R, t.ReadsLog d H c src R (t.report S c f π v R)

theorem Runs.valid {t : Ticket m q r L} {d : Desk} {f : MapKey (P t.z) (bits t.z)}
    {π : t.PolicyCode P bits σ} {v : t.Scene P bits} {src : Word}
    (ok : t.Runs d H S c f π v src) :
    t.Valid S H c d f (stagePlayer c t.k π) v src := by
  refine ⟨rfl,rfl,fun _ ↦ ok.initial,?_,?_,?_⟩
  · intro R l s
    rw [t.transcript_eq]
    have one := (ok.trace R).1 l s
    cases c <;> exact one
  · intro R N
    rw [t.transcript_eq]
    have one := (ok.trace R).2.1 N
    cases c <;> exact one
  · intro R
    rw [t.transcript_eq,Desk.Accepted,Guarded.checked_accept]
    exact (ok.trace R).2.2

end Ticket

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
