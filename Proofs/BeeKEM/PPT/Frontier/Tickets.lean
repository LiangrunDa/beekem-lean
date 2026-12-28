module

public import Proofs.BeeKEM.PPT.Frontier.DeskValue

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

open Pack
open Pack.Keyed (Policy)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)

structure Ticket (m q r L : Nat → Nat) where
  z : Nat
  k : Nat
  a : Fin (Phase.Private.count r z)
  i : Fin (L z)
  j : Wide.Slot (q z)
  b : Bool

namespace Ticket

variable (t : Ticket m q r L)

def input (v : Word) := cellInput t.z t.k (toss t.a) t.i.val t.j.val t.b v

def policy (H : Book m q L w) (P : Nat → Suite) :
    Policy.Family (P t.z) (m t.z) (q t.z) (Varying.height q t.z) (L t.z) :=
  fun _ ↦ bookPolicy H P t.z t.k t.a.val

abbrev Scene (P : Nat → Suite) (bits : Nat → Nat) :=
  Pack.Input (P t.z) (bits t.z) (m t.z) (q t.z) (Varying.height q t.z)

def Valid (S : Setup P bits) (H : Book m q L w) (c : Bool) (d : Desk)
    (f : MapKey (P t.z) (bits t.z)) (π : Derived.Tagged (P t.z) (bits t.z) (m t.z) (q t.z))
    (v : t.Scene P bits) (src : Word) : Prop :=
  d.Correct (t.input src) (t.policy H P) (Varying.positive q t.z) f (S.fill t.z) t.k π
    (S.pad t.z) c t.j t.b t.i v

theorem Valid.run {t : Ticket m q r L} {d : Desk} {f : MapKey (P t.z) (bits t.z)}
    {π : Derived.Tagged (P t.z) (bits t.z) (m t.z) (q t.z)}
    {v : t.Scene P bits} {src : Word}
    (ok : t.Valid S H c d f π v src)
    (agree : agreesCode src = Pack.agrees (S.e t.z) v.side.1.1.1) :
    (d.checks m q).execute m q (t.input src) =
      observeMask (t.policy H P) (Varying.positive q t.z) f (S.fill t.z) t.k π
        (S.pad t.z) (S.e t.z) c t.j t.b t.i v :=
  (Desk.Correct.checks ok (m := m) (q := q) rfl rfl).execute rfl rfl (S.e t.z) agree

end Ticket

def Desk.Raw (d : Desk) (p : Inputs S W m q r) (H : Book m q L w)
    (B : Nat → Phase.Private.Original P bits m σ r) (c : Bool) : Prop :=
  ∀ (t : Ticket m q r L) ps side vs us, t.Valid S H c d (plain (S.e t.z))
    (rawTestPlayer q B c t.z t.k t.a.val) ⟨ps,side,Derived.tags side.1.1.1,vs,us⟩
    (rawViewCode W t.z ps (p.reserve.code t.z side) vs us)

def Desk.Flex (d : Desk) (p : Inputs S W m q r) (H : Book m q L w)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) (c : Bool) : Prop :=
  ∀ (t : Ticket m q r L) ps side aux vs keys, t.Valid S H c d (derived (S.enc t.z))
    (flexTestPlayer U c t.z t.k t.a.val)
    ⟨ps,side,Function.update (Derived.tags side.1.1.1) t.j aux,vs,S.enc t.z ∘ keys⟩
    (flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs keys)

variable {d : Desk}

theorem Desk.Raw.uniform (ok : d.Raw p H B c) (time : d.Time) : RawUniform p H B c := by
  refine ⟨(d.checks m q).execute m q, (time.checks p.size).execute p.size,?_⟩
  intro z k a i s b ps side vs us
  rw [rawCell_observe]
  exact (ok ⟨z,k,a,i,s,b⟩ ps side vs us).run (agreesCode_raw p z ps side vs us)

theorem Desk.Flex.uniform (ok : d.Flex p H U c) (time : d.Time) : FlexUniform p H U c := by
  refine ⟨(d.checks m q).execute m q, (time.checks p.size).execute p.size,?_⟩
  intro z k a i s b ps side aux vs keys
  rw [flexCell_observe]
  exact (ok ⟨z,k,a,i,s,b⟩ ps side aux vs keys).run (agreesCode_flex p z ps side aux vs keys)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
