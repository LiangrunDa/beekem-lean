module

public import Proofs.BeeKEM.PPT.Frontier.CopyFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Agreement Copies
open Select.Meter (Actor)
open TreeStack (size_pair size_unary)
open Inspect (qTag)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}

section

variable {z n i : Nat} {f : Client.Extract} {room : Nat → Nat}
    {w tape table tags : Word} {τ : Type} {s : τ}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {u : Bank (P z) (m z) (q z)}

private theorem prepare_tags (eq : f (z,w) = (tape,table)) (tags y : Word) :
    Client.prepare f (clientInput z w tags y) =
      pair (pair (encUnary z) table) (clientInput z tape tags y) := by
  simp only [Client.prepare, clientInput, qTag, left_pair, right_pair, size_unary, eq]

private theorem trace_tags (fit : Client.Room f room) (eq : f (z,w) = (tape,encode S z u))
    (live : Limited (actor u C) ((channel S W m).initial z w tags) (responseCode S W z) n i s) :
    (pair (encUnary z) (encode S z u)).length ≤ room n ∧
      Limited C ((channel S W m).initial z tape tags) (responseCode S W z) (room n) i s := by
  induction live with
  | boot y short =>
    have cap := fit.start n _ short
    simp only [Channel.initial, prepare_tags eq] at cap
    rw [size_pair] at cap
    exact ⟨by omega, .boot y ((Nat.le_add_left _ _).trans cap)⟩
  | @after i st req _ go y hy ih =>
    change (C.move st).value = .inr req at go
    rw [Client.resumed u go]
    refine ⟨ih.1, .after ih.2 go _ ?_⟩
    rw [Client.reply_length]
    exact hy.trans (fit.le n)

end

theorem realizes (p : Inputs S W m q r) (client : FlexClient (channel S W m) W T)
    {f : Nat × Word → Word × Word}
    (fast : ComputableInPolyTime f (encProd encUnary encBits) (encProd encBits encBits)) :
    ∃ (a : Driver) (bound : Nat → Nat), a.Time ∧ PolynomiallyBounded bound ∧
      ∀ z (t : Fin (Phase.Private.count r z)) (u : Bank (P z) (m z) (q z)) (w : Word),
        f (z,w) = (toss t, encode S z u) → ∀ ids : Wide.Slot (q z) → (P z).PK, ∃ e,
          Acts a (actor u ((T z t).value ids).value) ((channel S W m).request z)
            ((channel S W m).initial z w (publicCode W z ids)) ((channel S W m).response z)
            e (q z+1) bound := by
  obtain ⟨a,b,time,poly,run⟩ := client
  obtain ⟨room,fit⟩ := Client.room_exists fast
  refine ⟨Client.drive m q f a,Client.space room b,Client.drive_time p.size fast time,
    Client.space_poly fit.poly poly,?_⟩
  intro z t u w eq ids
  obtain ⟨e,ok⟩ := run z t ids
  refine ⟨fun s ↦ pair (pair (encUnary z) (encode S z u)) (e s), ?_, ?_, ?_, ?_⟩
  · intro y
    simp only [Client.drive, Channel.initial, prepare_tags eq, left_pair, right_pair]
    exact congrArg (pair (pair (encUnary z) (encode S z u))) (ok.boot y)
  · intro i s live le
    simp only [Client.drive, right_pair]
    exact ok.move i s (Client.reached live) le
  · intro i s live lt req go y
    have reach := Client.reached live
    change (((T z t).value ids).value.move s).value = .inr req at go
    have asked := ok.move i s reach lt.le
    have next := ok.resume i s reach lt req go
    simp only [channel] at asked next
    simp only [Client.drive, left_pair, right_pair, qTag, size_unary, asked,
      go, command, channel, Client.forward_value, next, Client.resumed u go]
  · intro n i s live le
    obtain ⟨cap,old⟩ := trace_tags fit eq live
    rw [size_pair, Client.space]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cap) _)
      (ok.size (room n) i s old le)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally
