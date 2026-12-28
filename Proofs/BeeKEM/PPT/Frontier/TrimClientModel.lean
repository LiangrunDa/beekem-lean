module

public import Proofs.BeeKEM.PPT.Frontier.TrimClientDrive

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient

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

section Model

variable {D : Suite} {N : Nat} {τ : Type} (p : Veil.Plan (User M)) (fill : D.SK) (k : Nat)
    (C : Actor (User M) (Response (User M) D N) τ)
    (s : Board M D N τ) (y : Response (User M) D N)

def actor : Actor (User M) (Response (User M) D N) (Board M D N τ) :=
  Veil.protectedCode p k (Redact.machine fill k C)

theorem actor_boot :
    ((actor p fill k C).boot y).value = (0,none,Observe.start,y,none,(C.boot y).value) := rfl

theorem actor_move :
    ((actor p fill k C).move s).value =
      (EndFilter.output (Veil.test k) s.2.2.1 (C.move s.2.2.2.2.2).value).value.map id
        (Veil.send p s.1) := rfl

theorem requested {p : Veil.Plan (User M)} {fill : D.SK} {k : Nat}
    {C : Actor (User M) (Response (User M) D N) τ} {s : Board M D N τ}
    {r : Request (User M)} (go : ((actor p fill k C).move s).value = .inr r) :
    ∃ t, (C.move s.2.2.2.2.2).value = .inr t := by
  rw [actor_move] at go
  cases action : (C.move s.2.2.2.2.2).value with
  | inl => simp only [action, EndFilter.output, Sum.map_inl, reduceCtorEq] at go
  | inr t => exact ⟨t,rfl⟩

theorem actor_resume (req : Request (User M)) (go : (C.move s.2.2.2.2.2).value = .inr req) :
    ((actor p fill k C).resume s y).value =
      let ans := Veil.answer p s.1 s.2.1 req y
      (s.1+1, Veil.record s.2.1 (Veil.send p s.1 req) y,
        (Observe.step s.2.2.1 req).value, s.2.2.2.1, Veil.record s.2.2.2.2.1 req ans,
        (C.resume s.2.2.2.2.2 (Redact.rebuild fill k s.2.2.2.1 s.2.2.2.2.1 req ans)).value) := by
  simp only [actor, Veil.protectedCode, Veil.machine, EndFilter.machine, Redact.machine, go]
  rfl

end Model

variable {τ : Type} {k : Nat} {a : Driver} {bound room : Nat → Nat}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word} {f : Code} {p : Veil.Plan (User (m z))}
    {s : Board (m z) (P z) (bits z) τ}

def memory (S : Setup P bits) (W : Wire P) (m q : Nat → Nat) (z k : Nat) (tape : Word)
    (e : τ → Word) (s : Board (m z) (P z) (bits z) τ) : Word :=
  pair (info z k s.1 tape) (ClientView.store S W m q z k e s)

variable (matchesPlan : Matches f z k tape p)
    (ok : Acts a C requestCode (windowInput k ∘ ClientView.entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound)

include ok

theorem program_boot (f : Code) (p : Veil.Plan (User (m z)))
    (y : Response (User (m z)) (P z) (bits z)) :
    (program S m q f a).boot (windowInput k (ClientView.entry (m := m) S W z tape tags y)) =
      memory S W m q z k tape e ((actor p (S.fill z) (effective q z k) C).boot y).value := by
  have init := ok.boot y
  simp only [ClientView.entry, Function.comp_apply, windowInput, clientInput] at init
  simp only [program, ClientView.entry, Function.comp_apply, windowInput, clientInput, settings, qTag, qWho,
    qSeen, ctr, left_pair, right_pair, size_unary, actor_boot, memory, ClientView.store, init]
  rfl

include matchesPlan

theorem program_move (clean : Clean (q z) i s.2.2.1)
    (reach : C.Reached i s.2.2.2.2.2) (le : i ≤ q z+1) :
    (program S m q f a).move (memory S W m q z k tape e s) =
      command requestCode ((actor p (S.fill z) (effective q z k) C).move s).value := by
  simp only [program, memory, ClientView.store, ClientView.pack, ClientView.header, qWho, qTarget, right_pair, left_pair,
    unaryWord_length, ok.move i _ reach le, checkShadow_value _ _ clean le, actor_move]
  cases (C.move s.2.2.2.2.2).value with
  | inl => rfl
  | inr req =>
    simp only [command, Bool.false_eq_true, ite_false, send_value (matchesPlan.valid s.1 req)]
    rfl

theorem program_resume (clean : Clean (q z) i s.2.2.1)
    (lo : Public.boundary s.2.1 < q z+2) (li : Public.boundary s.2.2.2.2.1 < q z+2)
    (reach : C.Reached i s.2.2.2.2.2) (lt : i < q z+1) (req : Request (User (m z)))
    (go : (C.move s.2.2.2.2.2).value = .inr req) (y : Response (User (m z)) (P z) (bits z)) :
    (program S m q f a).resume (memory S W m q z k tape e s, responseCode S W z y) =
      memory S W m q z k tape e ((actor p (S.fill z) (effective q z k) C).resume s y).value := by
  have lc := clean.kept.rank.trans_lt (Nat.succ_lt_succ lt)
  have valid := matchesPlan.valid s.1 req
  have usr := reply_value S W z (q z) (S.fill z) (effective q z k) s.2.2.2.1 s.2.1
    s.2.2.2.2.1 lo.le li.le valid y
  have inn := update_value S W z (q z) s.2.1 s.2.2.2.2.1 li valid y
  simp only [program, memory, ClientView.store, ClientView.pack, ClientView.header, qTag, qWho, qTarget, qSeen, right_pair,
    left_pair, unaryWord_length, ok.move i _ reach lt.le, go, command, nextInfo_value,
    send_value valid, updateCache_value treeBuilder S W z (q z) _ lo,
    shadowStep_value treeBuilder (q z) _ lc, inn, usr, ok.resume i _ reach lt req go,
    actor_resume p _ _ C s y req go]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TrimClient
