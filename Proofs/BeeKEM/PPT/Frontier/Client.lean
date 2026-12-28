module

public import Proofs.BeeKEM.PPT.Frontier.Reach
public import Proofs.BeeKEM.PPT.Frontier.ProgramsGame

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

structure Channel (P : Nat → Suite) (bits m : Nat → Nat) where
  request : ∀ z, Request (User (m z)) → Word
  response : ∀ z, Phase.Answer (User (m z)) (P z) (bits z) → Word

def clientInput (z : Nat) (tape tags reply : Word) : Word :=
  pair (encUnary z) (pair tape (pair tags reply))

def windowInput (k : Nat) (w : Word) : Word := pair (encUnary k) w

def readyInput (d k : Nat) (w : Word) : Word := pair (encUnary d) (windowInput k w)

def Channel.initial (ch : Channel P bits m) (z : Nat) (tape tags : Word)
    (y : Phase.Answer (User (m z)) (P z) (bits z)) : Word :=
  clientInput z tape tags (ch.response z y)

section Player

variable {X R τ : Type}

inductive Limited (V : Actor X R τ) (start reply : R → Word) (n : Nat) : Nat → τ → Prop
  | boot (y : R) (short : (start y).length ≤ n) : Limited V start reply n 0 (V.boot y).value
  | after {i : Nat} {s : τ} {req : Request X} (prior : Limited V start reply n i s)
      (asked : (V.move s).value = .inr req) (y : R) (short : (reply y).length ≤ n) :
      Limited V start reply n (i+1) (V.resume s y).value

variable {V : Actor X R τ} {start start' reply : R → Word} {n i : Nat} {s : τ}

theorem Limited.reached (ok : Limited V start reply n i s) : V.Reached i s := by
  induction ok with
  | boot y => exact .start y
  | after _ asked y _ ih => exact .after ih asked y

theorem Limited.change_start (ok : Limited V start reply n i s)
    (le : ∀ y, (start y).length ≤ n → (start' y).length ≤ n) :
    Limited V start' reply n i s := by
  induction ok with
  | boot y h => exact .boot y (le y h)
  | after _ asked y h ih => exact .after ih asked y h

structure Acts (a : Driver) (V : Actor X R τ) (req : Request X → Word)
    (start reply : R → Word) (e : τ → Word) (d : Nat) (bound : Nat → Nat) : Prop where
  boot : ∀ y, a.boot (start y) = e (V.boot y).value
  move : ∀ i s, V.Reached i s → i ≤ d → a.move (e s) = command req (V.move s).value
  resume : ∀ i s, V.Reached i s → i < d → ∀ r, (V.move s).value = .inr r →
    ∀ y, a.resume (e s,reply y) = e (V.resume s y).value
  size : ∀ n i s, Limited V start reply n i s → i ≤ d → (e s).length ≤ bound n

def omitWindow (a : Driver) : Driver := { a with boot := a.boot ∘ right }

theorem omitWindow_time {a : Driver} (h : a.Time) : (omitWindow a).Time :=
  ⟨h.boot.comp (right_time id'), h.move, h.resume⟩

theorem windowInput_length (k : Nat) (w : Word) : w.length ≤ (windowInput k w).length := by
  simp only [windowInput, pair, frame, length_encProd, encBits_apply]
  omega

theorem Acts.omitWindow {a : Driver} {req : Request X → Word} {e : τ → Word}
    {d : Nat} {bound : Nat → Nat} (ok : Acts a V req start reply e d bound) (k : Nat) :
    Acts (Fields.omitWindow a) V req (windowInput k ∘ start) reply e d bound where
  boot y := by simp only [Fields.omitWindow, Function.comp_apply, windowInput, right_pair, ok.boot]
  move := ok.move
  resume := ok.resume
  size n i s reach le := ok.size n i s
    (reach.change_start fun _ h ↦ (windowInput_length k _).trans h) le

end Player

variable {ch : Channel P bits m} {A : Phase.Private.Original P bits m σ r}
    {T : Phase.Private.Tagged P bits m q σ r}

def RawClient (ch : Channel P bits m) (q : Nat → Nat)
    (A : Phase.Private.Original P bits m σ r) : Prop :=
  ∃ (a : Driver) (bound : Nat → Nat), a.Time ∧ PolynomiallyBounded bound ∧
    ∀ z (t : Fin (Phase.Private.count r z)), ∃ e,
      Acts a (A z t).value (ch.request z) (ch.initial z (toss t) []) (ch.response z) e
        (q z+1) bound

def FlexClient (ch : Channel P bits m) (W : Wire P) (T : Phase.Private.Tagged P bits m q σ r) :
    Prop :=
  ∃ (a : Driver) (bound : Nat → Nat), a.Time ∧ PolynomiallyBounded bound ∧
    ∀ z (t : Fin (Phase.Private.count r z)) (tags : Wide.Slot (q z) → (P z).PK), ∃ e,
      Acts a ((T z t).value tags).value (ch.request z)
        (ch.initial z (toss t) (publicCode W z tags)) (ch.response z) e (q z+1) bound

def RawControl (ch : Channel P bits m) (q : Nat → Nat)
    (B : Nat → Phase.Private.Original P bits m σ r) : Prop :=
  ∃ (a : Driver) (bound : Nat → Nat), a.Time ∧ PolynomiallyBounded bound ∧
    ∀ z k (t : Fin (Phase.Private.count r z)), ∃ e,
      Acts a (B (clipped q z k) z t).value (ch.request z)
        (windowInput k ∘ ch.initial z (toss t) []) (ch.response z) e (q z+1) bound

def FlexControl (ch : Channel P bits m) (W : Wire P)
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Prop :=
  ∃ (a : Driver) (bound : Nat → Nat), a.Time ∧ PolynomiallyBounded bound ∧
    ∀ z k (t : Fin (Phase.Private.count r z)) (tags : Wide.Slot (q z) → (P z).PK), ∃ e,
      Acts a ((U (clipped q z k) z t).value tags).value (ch.request z)
        (windowInput k ∘ ch.initial z (toss t) (publicCode W z tags)) (ch.response z) e
        (q z+1) bound

theorem RawClient.control (h : RawClient ch q A) : RawControl ch q (fun _ ↦ A) := by
  obtain ⟨a,b,time,poly,ok⟩ := h
  refine ⟨omitWindow a,b,omitWindow_time time,poly,fun z k t ↦ ?_⟩
  obtain ⟨e,acts⟩ := ok z t
  exact ⟨e,acts.omitWindow k⟩

theorem FlexClient.control (h : FlexClient ch W T) : FlexControl ch W (fun _ ↦ T) := by
  obtain ⟨a,b,time,poly,ok⟩ := h
  refine ⟨omitWindow a,b,omitWindow_time time,poly,fun z k t tags ↦ ?_⟩
  obtain ⟨e,acts⟩ := ok z t tags
  exact ⟨e,acts.omitWindow k⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
