module

public import Proofs.BeeKEM.PPT.Frontier.FocusClientDrive

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Phase.Private Phase.Private.Window
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)
open TreeStack (size_pair size_unary)
open ClientView (ctr)
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

variable {τ : Type} {a : Driver} {bound : Nat → Nat}
    {t : Tape bits q r z} {tags : Word} {e : τ → Word}
    {C : Actor (User (m z)) (Phase.Answer (User (m z)) (P z) (bits z)) τ}
    {g : Phase.Seen (User (m z)) (P z)} {qs : List (Query (User (m z)))} {j : Nat} {s : τ}

theorem store_pack (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) (e : τ → Word)
    (s : τ) (g : Phase.Seen (User (m z)) (P z)) (qs : List (Query (User (m z)))) (j : Nat) :
    store (P := P) m k t e (Phase.Meter.pack s g qs j) =
    pack (config m k t) j (cache (q z) (Phase.Meter.store g)) (logCode qs.reverse) (e s) := rfl

theorem config_M (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) :
    (left (left (config m k t))).length = m z := by
  simp only [config, control, ClientLast.config, left_pair, unaryWord_length]

theorem config_Q (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) :
    (left (right (left (config m k t)))).length = q z := by
  simp only [config, control, ClientLast.config, left_pair, right_pair, unaryWord_length]

theorem config_k (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) :
    (right (right (left (config m k t)))).length = Phase.cap (q z+1) (clipped q z k) := by
  simp only [config, control, ClientLast.config, left_pair, right_pair, unaryWord_length]

theorem route_config (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) (j : Nat)
    (req : Request (User (m z))) :
    route (config m k t) j (requestCode req) =
      requestCode (Phase.send (options t).1.lo (options t).1.hi j req) :=
  route_value _ _ _ _ _

theorem respond_config (m : Nat → Nat) (k : Nat) (t : Tape bits q r z) (j : Nat)
    (req : Request (User (m z))) (y : Phase.Answer (User (m z)) (P z) (bits z)) :
    respond (config m k t) j (requestCode req) (responseCode S W z y) =
      responseCode S W z (Phase.respond ((options t).1.front (options t).2) j req y) :=
  respond_value S W z _ _ _ _ _ _

variable (ok : Acts a C requestCode (ClientView.entry (m := m) S W z (toss (first t)) tags)
    (responseCode S W z) e (q z+1) bound)

include ok

theorem drive_boot (k : Nat) (y : Phase.Answer (User (m z)) (P z) (bits z)) :
    (drive bits m q r a).boot
      (windowInput k (ClientView.entry (m := m) S W z (toss t) tags y)) =
      store (P := P) m k t e ((actor (P := P) k t C).boot y).value := by
  have input := ok.boot y
  simp only [ClientView.entry, Function.comp_apply, clientInput] at input
  simp only [drive, ClientView.entry, Function.comp_apply, setup_value, left_pair, right_pair]
  simp only [windowInput, clientInput, qSeen, right_pair, left_pair, input]
  rfl

theorem drive_move (k : Nat) (log : Journal W z (q z) i n g qs j)
    (live : C.Reached i s) (le : i ≤ q z+1) :
    (drive bits m q r a).move (store (P := P) m k t e (Phase.Meter.pack s g qs j)) =
      command requestCode
        ((actor (P := P) k t C).move (Phase.Meter.pack s g qs j)).value := by
  simp only [store_pack, drive, pack, qWho, qSeen, ctr, left_pair, right_pair,
    unaryWord_length, config_Q, config_k, check_value g qs.reverse _ (log.state.dag le),
    ok.move i _ live le, actor, Phase.Meter.decision]
  cases (C.move s).value with
  | inl => rfl
  | inr req =>
    simp only [command, Bool.false_eq_true, ite_false, route_config]

theorem drive_resume (k : Nat) (log : Journal W z (q z) i n g qs j)
    (live : C.Reached i s) (lt : i < q z+1) (req : Request (User (m z)))
    (go : (C.move s).value = .inr req) (y : Phase.Answer (User (m z)) (P z) (bits z)) :
    (drive bits m q r a).resume
      (store (P := P) m k t e (Phase.Meter.pack s g qs j), responseCode S W z y) =
      store (P := P) m k t e ((actor (P := P) k t C).resume (Phase.Meter.pack s g qs j) y).value := by
  have rank := log.state.rank.trans_lt (Nat.succ_lt_succ lt)
  rw [replied k t g qs j req go y]
  simp only [drive, store_pack, pack, qTag, qWho, qSeen, ctr, left_pair, right_pair,
    unaryWord_length, config_M, config_Q, ok.move i _ live lt.le, go, command,
    charge_value, respond_config, ok.resume i _ live lt req go, List.reverse_cons,
    advance_value (q z) S W z g rank, note_value (q z) S W z g, snocLog_value]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.FocusClient
