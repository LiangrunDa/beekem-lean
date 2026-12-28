module

public import Proofs.BeeKEM.PPT.Frontier.CopyClientDrive

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies.Client

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Agreement
open Select.Meter (Actor)
open Inspect (qTag qWho qSeen qTag_time qWho_time qSeen_time)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {M Q z : Nat} {A : Type} {enc : A ↪ Word}

open TreeStack (size_pair size_unary)

variable {τ : Type} {i n : Nat} {a : Driver} {f : Extract} {room bound : Nat → Nat}
    {e : τ → Word} {w tape : Word} {s : τ}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {u : Bank (P z) (m z) (q z)}

theorem resumed (u : Bank (P z) (m z) (q z)) {req : Request (User (m z))}
    (go : (C.move s).value = .inr req) (y : Response (User (m z)) (P z) (bits z)) :
    (actor u C).resume s y = C.resume s (reply u req y) := by
  simp only [actor, go]

theorem reached (live : (actor u C).Reached i s) : C.Reached i s := by
  induction live with
  | start y => exact .start y
  | @after i s req _ go y ih =>
    change (C.move s).value = .inr req at go
    rw [resumed u go]
    exact .after ih go _

theorem Room.trace (fit : Room f room) (eq : f (z,w) = (tape,encode S z u))
    (live : Limited (actor u C) (fun y ↦ clientInput z w [] (responseCode S W z y)) (responseCode S W z) n i s) :
    (pair (encUnary z) (encode S z u)).length ≤ room n ∧
      Limited C (fun y ↦ clientInput z tape [] (responseCode S W z y)) (responseCode S W z) (room n) i s := by
  induction live with
  | boot y short =>
    have cap := fit.start n _ short
    simp only [prepare_value eq] at cap
    rw [size_pair] at cap
    refine ⟨by omega, .boot y ?_⟩
    exact (Nat.le_add_left _ _).trans cap
  | @after i st req _ go y hy ih =>
    change (C.move st).value = .inr req at go
    rw [resumed u go]
    refine ⟨ih.1, .after ih.2 go _ ?_⟩
    rw [reply_length]
    exact hy.trans (fit.le n)

theorem Room.acts (fit : Room f room) (eq : f (z,w) = (tape,encode S z u))
    (ok : Acts a C requestCode (fun y ↦ clientInput z tape [] (responseCode S W z y)) (responseCode S W z)
      e (q z+1) bound) :
    Acts (drive m q f a) (actor u C) requestCode (fun y ↦ clientInput z w [] (responseCode S W z y))
      (responseCode S W z) (fun s ↦ pair (pair (encUnary z) (encode S z u)) (e s))
      (q z+1) (space room bound) where
  boot y := by
    simp only [drive, prepare_value eq, left_pair, right_pair]
    exact congrArg (pair (pair (encUnary z) (encode S z u))) (ok.boot y)
  move i s live le := by
    simp only [drive, right_pair]
    exact ok.move i s (reached live) le
  resume i s live lt req go y := by
    have reach := reached live
    change (C.move s).value = .inr req at go
    simp only [drive, left_pair, right_pair, qTag, size_unary, ok.move i s reach lt.le,
      go, command, forward_value, ok.resume i s reach lt req go, resumed u go]
  size n i s live le := by
    obtain ⟨cap,old⟩ := fit.trace eq live
    rw [size_pair, space]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cap) _)
      (ok.size (room n) i s old le)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies.Client

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {D : Phase.Private.Original P bits m σ r}

theorem realizes (p : Inputs S W m q r) (client : RawClient (channel S W m) q D)
    {f : Nat × Word → Word × Word}
    (fast : ComputableInPolyTime f (encProd encUnary encBits) (encProd encBits encBits)) :
    ∃ (a : Driver) (bound : Nat → Nat), a.Time ∧ PolynomiallyBounded bound ∧
      ∀ z (t : Fin (Phase.Private.count r z)) (u : Bank (P z) (m z) (q z)) (w : Word),
        f (z,w) = (toss t, encode S z u) → ∃ e,
          Acts a (actor u (D z t).value) ((channel S W m).request z)
            ((channel S W m).initial z w []) ((channel S W m).response z) e (q z+1) bound := by
  obtain ⟨a,b,time,poly,run⟩ := client
  obtain ⟨room,fit⟩ := Client.room_exists fast
  refine ⟨Client.drive m q f a,Client.space room b,Client.drive_time p.size fast time,
    Client.space_poly fit.poly poly,?_⟩
  intro z t u w eq
  obtain ⟨e,ok⟩ := run z t
  exact ⟨_,fit.acts (W := W) (C := (D z t).value) (e := e) eq ok⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
