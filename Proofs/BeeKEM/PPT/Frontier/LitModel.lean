module

public import Proofs.BeeKEM.PPT.Frontier.LitDrive

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

namespace HistoryClient

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement Levels.Family ClientView
open Inspect (qTag qWho qTarget qSeen)
open TreeStack (size_pair size_unary)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i z : Nat} {A : Type} {enc : A ↪ Word}

open VisibleRoute.Prefix (index)
open TrimClient (memory info nextInfo space)

open TrimClient (nextInfo_value reply_value update_value send_value)

variable {τ : Type} {k : Nat} {a : Driver} {bound room : Nat → Nat}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word} {f : Code} {j : Nat}
    {s : Board (m z) (P z) (bits z) τ}

variable (matchesPlan : f ((z,k),tape) = j)
    (ok : Acts a C requestCode (windowInput k ∘ ClientView.entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound)

include ok

theorem program_boot (f : Code) (j : Nat)
    (y : Response (User (m z)) (P z) (bits z)) :
    (program S m q f a).boot (windowInput k (ClientView.entry (m := m) S W z tape tags y)) =
      memory S W m q z k tape e ((actor j (S.fill z) (effective q z k) C).boot y).value := by
  have init := ok.boot y
  simp only [ClientView.entry, Function.comp_apply, windowInput, clientInput] at init
  simp only [program, ClientView.entry, Function.comp_apply, windowInput, clientInput, settings, qTag, qWho,
    qSeen, ctr, left_pair, right_pair, size_unary, actor_boot, memory, ClientView.store, init]
  rfl

include matchesPlan

theorem program_move (lo : Public.boundary s.2.1 ≤ q z+2)
    (reach : C.Reached i s.2.2.2.2.2) (le : i ≤ q z+1) :
    (program S m q f a).move (memory S W m q z k tape e s) =
      command requestCode ((actor j (S.fill z) (effective q z k) C).move s).value := by
  simp only [program, memory, ClientView.store, ClientView.pack, ClientView.header, qTag, right_pair, left_pair,
    unaryWord_length, ok.move i _ reach le, actor_move]
  cases (C.move s.2.2.2.2.2).value with
  | inl => rfl
  | inr req =>
    simp only [command, Bool.false_eq_true, ite_false, send_value (amount_valid (W := W) matchesPlan s.2.1 req lo s.1 0), send_eq]
    rfl

theorem program_resume (clean : Clean (q z) i s.2.2.1)
    (lo : Public.boundary s.2.1 < q z+2) (li : Public.boundary s.2.2.2.2.1 < q z+2)
    (reach : C.Reached i s.2.2.2.2.2) (lt : i < q z+1) (req : Request (User (m z)))
    (go : (C.move s.2.2.2.2.2).value = .inr req) (y : Response (User (m z)) (P z) (bits z)) :
    (program S m q f a).resume (memory S W m q z k tape e s, responseCode S W z y) =
      memory S W m q z k tape e ((actor j (S.fill z) (effective q z k) C).resume s y).value := by
  have lc := clean.kept.rank.trans_lt (Nat.succ_lt_succ lt)
  rw [resume_eq S W z j _ C s y req go]
  have valid := amount_valid (W := W) matchesPlan s.2.1 req lo.le s.1 (responseCode S W z y).length
  have usr := reply_value S W z (q z) (S.fill z) (effective q z k) s.2.2.2.1 s.2.1
    s.2.2.2.2.1 lo.le li.le valid y
  have inn := update_value S W z (q z) s.2.1 s.2.2.2.2.1 li valid y
  simp only [program, memory, ClientView.store, ClientView.pack, ClientView.header, qTag, qWho, qTarget, qSeen, right_pair,
    left_pair, unaryWord_length, ok.move i _ reach lt.le, go, command, nextInfo_value,
    send_value valid, updateCache_value treeBuilder S W z (q z) _ lo,
    shadowStep_value treeBuilder (q z) _ lc, inn, usr, ok.resume i _ reach lt req go,
    TrimClient.actor_resume _ _ _ C s y req go]

end HistoryClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
