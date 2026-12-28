module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireActual

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {M b : ℕ} {c : Code Word} {f : Codec.Field c} {v : Meta.Frame (Fin M)}
  {w : Word} {xs : Patch Word Word} {out : Named M Word Word}
variable {Q : ℕ} {β : Type}

structure Result (Q M : ℕ) (β : Type) where
  output : Option (Station Q M Word β Word × Option Meter)
  ticks : ℕ
  checks : ℕ

def serve (s : Station Q M Word β Word) (x : Fin M) (field : Codec.Field c)
    (b : ℕ) (auth : Meta.Auth M) (group input : Word) (C : Local)
    (z : ℕ) (encode : β → Word) (k : ℕ) : Result Q M β :=
  let frame := read x field b auth group input
  let processed := frame.message.bind fun msg ↦ process s x msg C z encode k
  ⟨processed,frame.ticks+6,frame.checks⟩

def Result.current (ans : Result Q M β) (old : Station Q M Word β Word) :=
  (ans.output.map Prod.fst).getD old

structure Runs (ans : Result Q M β) (verified : Bool) (L : ℕ)
    (s updated : Station Q M Word β Word) (r : Meter) : Prop where
  output : ans.output = (if verified then some (updated,some r) else none)
  state : ans.current s = (if verified then updated else s)
  steps : ans.ticks ≤ 8000*L+30
  checks : ans.checks = 1

theorem connect (decoded : Parsed f b v w out)
    (x : Fin M) (auth : Meta.Auth M) (C : Local) (z : ℕ) (encode : β → Word) (k : ℕ)
    {s updated : Station Q M Word β Word} {r : Meter}
    (opened : process s x out C z encode k = some (updated,some r)) :
    Runs (serve s x f b auth v.group w C z encode k) (valid x v auth)
      w.length s updated r := by
  obtain ⟨message,cost,one⟩ := decoded.verified x auth
  have op : (serve s x f b auth v.group w C z encode k).output =
      (if valid x v auth then some (updated,some r) else none) := by
    dsimp only [serve]
    rw [message]
    split
    · exact opened
    rfl
  refine ⟨op,?_,(Nat.add_le_add_right cost 6).trans (by omega),one⟩
  rw [Result.current,op]
  split <;> rfl

def due (extra : ℕ) (verified : Bool) (serviceCost : ℕ) :=
  extra + if verified then serviceCost else 0

structure Cost (total L n : ℕ) (fork : Prop) : Prop where
  sequential : ¬fork → total ≤ 8000*L + 65 + 14*Nat.clog 2 (n+2)
  merged : fork → total ≤ 8000*L + 52 + 15*n + 6*Nat.clog 2 n

theorem total {ans : Result Q M β} {verified : Bool} {L n price : ℕ}
    {s updated : Station Q M Word β Word} {r : Meter} {fork : Prop}
    (ran : Runs ans verified L s updated r) (fee : Fee price n fork) :
    Cost (due ans.ticks verified price) L n fork := by
  have bits := ran.steps
  constructor
  · intro single
    have count := fee.sequential single
    rw [due]
    split <;> omega
  intro multi
  have count := fee.merged multi
  rw [due]
  split <;> omega

end BeeKEMVariants.Dynamic.D1ReadWire
