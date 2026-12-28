module

public import Proofs.BeeKEM.Security.OracleUnaryPrimitives

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

inductive Tree (Q : Type) (Y : Q → Type) where
  | stop (out : Tick Bool)
  | ask (steps : Nat) (q : Q) (next : Y q → Tree Q Y)

variable {Q : Type} {Y : Q → Type}

def Tree.run (answer : ∀ q, Y q) : Tree Q Y → List Q × Tick Bool
  | .stop out => ([],out)
  | .ask s q next =>
    let rest := run answer (next (answer q))
    (q :: rest.1,⟨rest.2.value,s+1+rest.2.steps⟩)

theorem Tree.calls (o : ∀ q, Y q) (v : Tree Q Y) :
    (v.run o).1.length ≤ (v.run o).2.steps := by
  induction v with
  | stop => exact Nat.zero_le _
  | ask s q next ih =>
    simp only [Tree.run,List.length_cons]
    have h := ih (o q)
    omega

def price (legal : List Q → Prop) (t : Tree Q Y) (b : Nat) : Prop :=
  ∀ o, legal (t.run o).1 ∧ (t.run o).2.steps ≤ b

def interact (p : Program (Tree Q Y)) (o : ∀ q, Y q) (t : Bits p.width) : Bool :=
  p.run (fun c _ ↦ (c.run o).2.value) (t,())

variable {n r : Nat} {P : Suite}

inductive Register (n r : Nat) where
  | enroll (user : Fin n)
  | test (ticket : Fin r) (a b : Fin n)
  | reveal (a b : Fin n)

def Reply (P : Suite) : Register n r → Type
  | .enroll _ => P.PK
  | .test .. | .reveal .. => P.DK

abbrev HK (P : Suite) (n r : Nat) := Tree (Register n r) (Reply P)

def untouched (a b : Fin n) : Register n r → Prop
  | .enroll _ => True
  | .test _ i j | .reveal i j => ¬ (a = i ∧ b = j) ∧ ¬ (a = j ∧ b = i)

def permitted (history : List (Register n r)) (a b : Fin n) : Prop :=
  a ≠ b ∧ .enroll a ∈ history ∧ .enroll b ∈ history ∧ ∀ x ∈ history, untouched a b x

def validRequest (reveal : Bool) (history : List (Register n r)) : Register n r → Prop
  | .enroll u => .enroll u ∉ history
  | .test i a b => permitted history a b ∧ ∀ u v, .test i u v ∉ history
  | .reveal a b => reveal = true ∧ permitted history a b

def chronological (valid : List Q → Q → Prop) : List Q → List Q → Prop
  | _, [] => True
  | history, x :: xs => valid history x ∧ chronological valid (x :: history) xs

def registered (reveal : Bool) (xs : List (Register n r)) : Prop :=
  chronological (validRequest reveal) [] xs

abbrev KeyTape (P : Suite) (n r : Nat) := (Fin n → Batch.Pair P) × (Fin r → P.DK)

def hkAnswer (b : Bool) (x : KeyTape P n r) : ∀ q : Register n r, Reply P q
  | .enroll u => (x.1 u).1
  | .test i u v => if b then P.share (x.1 v).1 (x.1 u).2 else x.2 i
  | .reveal u v => P.share (x.1 v).1 (x.1 u).2

inductive Encryption (P : Suite) (n r : Nat) where
  | encrypt (ticket : Fin r) (user : Fin n) (m : P.SK)
  | test (ticket : Fin r) (user : Fin n) (l r : P.SK)

def Encryption.ticket : Encryption P n r → Fin r
  | .encrypt i .. | .test i .. => i

def Encryption.challenge : Encryption P n r → Bool
  | .encrypt .. => false
  | .test .. => true

def Encryption.same (len : P.SK → Nat) : Encryption P n r → Prop
  | .encrypt .. => True
  | .test _ _ l r => len l = len r

def admissible (len : P.SK → Nat) (xs : List (Encryption P n r)) : Prop :=
  xs.Pairwise (fun a b ↦ a.ticket ≠ b.ticket ∧ ¬(a.challenge = true ∧ b.challenge = true)) ∧
    ∀ x ∈ xs, x.same len

abbrev IND (P : Suite) (n r : Nat) := Tree (Encryption P n r) (fun _ ↦ P.CT)
abbrev CipherTape (P : Suite) (n r : Nat) := (Fin n → P.DK) × (Fin r → P.Coins)

def cpaAnswer (b : Bool) (x : CipherTape P n r) : Encryption P n r → P.CT
  | .encrypt i u m => P.enc (x.1 u) m (x.2 i)
  | .test i u l r => P.enc (x.1 u) (if b then l else r) (x.2 i)

end Proofs.BeeKEM.Security.Oracle.Paper
