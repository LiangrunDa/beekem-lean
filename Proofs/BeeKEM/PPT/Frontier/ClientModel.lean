module

public import Proofs.BeeKEM.PPT.Frontier.ClientDrive

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)
open Levels Agreement
open Inspect (qTag qWho qTarget qSeen qOp)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {M Q n i : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

abbrev Board (M : Nat) (D : Suite) (N : Nat) (τ : Type) :=
  Veil.State (User M) D (Observe.State (User M) × Redact.Memory (User M) D N τ)

section Model

variable {D : Suite} {N : Nat} {τ : Type} (fill : D.SK) (k : Nat)
    (C : Actor (User M) (Response (User M) D N) τ)
    (s : Board M D N τ) (y : Response (User M) D N)

def adapt : Actor (User M) (Response (User M) D N) (Board M D N τ) :=
  Veil.protectedCode (Veil.quiet _) k (Redact.machine fill k C)

theorem adapt_boot :
    ((adapt fill k C).boot y).value = (0,none,Observe.start,y,none,(C.boot y).value) := rfl

theorem adapt_move :
    ((adapt fill k C).move s).value =
      (EndFilter.output (Veil.test k) s.2.2.1 (C.move s.2.2.2.2.2).value).value.map id
        (Veil.send (Veil.quiet _) s.1) := rfl

theorem asked {fill : D.SK} {k : Nat} {C : Actor (User M) (Response (User M) D N) τ}
    {s : Board M D N τ} {r : Request (User M)}
    (go : ((adapt fill k C).move s).value = .inr r) :
    ∃ t, (C.move s.2.2.2.2.2).value = .inr t := by
  rw [adapt_move] at go
  cases action : (C.move s.2.2.2.2.2).value with
  | inl b => simp only [action, EndFilter.output, Sum.map_inl, reduceCtorEq] at go
  | inr t => exact ⟨t,rfl⟩

theorem adapt_resume (req : Request (User M)) (go : (C.move s.2.2.2.2.2).value = .inr req) :
    ((adapt fill k C).resume s y).value =
      let resp := Veil.answer (Veil.quiet _) s.1 s.2.1 req y
      (s.1+1, Veil.record s.2.1 (Veil.send (Veil.quiet _) s.1 req) y,
        (Observe.step s.2.2.1 req).value, s.2.2.2.1, Veil.record s.2.2.2.2.1 req resp,
        (C.resume s.2.2.2.2.2 (Redact.rebuild fill k s.2.2.2.1 s.2.2.2.2.1 req resp)).value) := by
  simp only [adapt, Veil.protectedCode, Veil.machine, EndFilter.machine, Redact.machine, go]
  rfl

end Model

variable {τ : Type} {k : Nat} {a : Driver} {bound : Nat → Nat}
    {C : Actor (User (m z)) (Response (User (m z)) (P z) (bits z)) τ}
    {tape tags : Word} {e : τ → Word}

def entry (S : Setup P bits) (W : Wire P) (z : Nat) (tape tags : Word) :=
  clientInput z tape tags ∘ responseCode (M := m z) S W z

def store (S : Setup P bits) (W : Wire P) (m q : Nat → Nat) (z k : Nat) (e : τ → Word)
    (s : Board (m z) (P z) (bits z) τ) : Word :=
  pack (header S m q z k) (publicCache W z (q z) s.2.1) (shadow (q z) s.2.2.1)
    (responseCode S W z s.2.2.2.1) (publicCache W z (q z) s.2.2.2.2.1) (e s.2.2.2.2.2)

variable (B : Builder)
    (ok : Acts a C requestCode (entry (m := m) S W z tape tags) (responseCode S W z)
      e (q z+1) bound)
    (s : Board (m z) (P z) (bits z) τ)

include ok

theorem drive_boot (k : Nat) (y : Response (User (m z)) (P z) (bits z)) :
    (drive B S m q a).boot (windowInput k (entry (m := m) S W z tape tags y)) =
      store S W m q z k e ((adapt (S.fill z) (effective q z k) C).boot y).value := by
  have init := ok.boot y
  simp only [entry, Function.comp_apply] at init
  simp only [drive, entry, Function.comp_apply, windowInput, clientInput, right_pair,
    settings, qTag, qWho, qSeen, left_pair, encUnary_apply, List.length_replicate,
    adapt_boot, store]
  exact congrArg (pack (header S m q z k) absent (pair absent []) (responseCode S W z y)
    absent) init

theorem drive_move (k : Nat) (clean : Clean (q z) i s.2.2.1)
    (reach : C.Reached i s.2.2.2.2.2) (le : i ≤ q z+1) :
    (drive B S m q a).move (store S W m q z k e s) =
      command requestCode ((adapt (S.fill z) (effective q z k) C).move s).value := by
  simp only [drive, store, pack, header, qTag, qWho, qTarget, right_pair, left_pair,
    unaryWord_length, ok.move i _ reach le, checkShadow_value _ _ clean le, adapt_move]
  cases (C.move s.2.2.2.2.2).value with
  | inl => rfl
  | inr req =>
    simp only [command, Bool.false_eq_true, ite_false, reroute_value s.1 req]
    rfl

theorem drive_resume (k : Nat) (clean : Clean (q z) i s.2.2.1)
    (lo : Public.boundary s.2.1 < q z+2) (li : Public.boundary s.2.2.2.2.1 < q z+2)
    (reach : C.Reached i s.2.2.2.2.2) (lt : i < q z+1) (req : Request (User (m z)))
    (go : (C.move s.2.2.2.2.2).value = .inr req) (y : Response (User (m z)) (P z) (bits z)) :
    (drive B S m q a).resume (store S W m q z k e s, responseCode S W z y) =
      store S W m q z k e ((adapt (S.fill z) (effective q z k) C).resume s y).value := by
  have lc := clean.kept.rank.trans_lt (Nat.succ_lt_succ lt)
  have usr := toUser_value B S W z (q z) (S.fill z) (effective q z k) s.1
    s.2.2.2.1 s.2.1 s.2.2.2.2.1 lo.le li.le req y
  have inn := keepInner_value B S W z (q z) s.1 s.2.1 s.2.2.2.2.1 li req y
  simp only [drive, store, pack, header, qTag, qWho, qTarget, qSeen, right_pair, left_pair,
    unaryWord_length, ok.move i _ reach lt.le, go, command, reroute_value s.1 req,
    updateCache_value B S W z (q z) _ lo, shadowStep_value B (q z) _ lc, inn, usr,
    ok.resume i _ reach lt req go, adapt_resume _ _ C s y req go]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.ClientView
