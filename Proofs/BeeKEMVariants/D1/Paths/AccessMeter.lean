module

public import Proofs.BeeKEMVariants.D1.Paths.AccessPrefix

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
open D1Traverse

inductive Meter where
  | skip (blocks : ℕ)
  | expired (down ring : ℕ)
  | opened (out : Run) (ring : ℕ)

def Meter.out : Meter → Option Run
  | .skip _ | .expired .. => none
  | .opened u _ => some u

def Meter.indices : Meter → ℕ
  | .skip b => min b 2
  | .expired _ r | .opened _ r => 2+r

def Meter.blocks : Meter → ℕ
  | .skip b => b
  | .expired d r => 5+d+r
  | .opened u r => u.cost ⟨5,r,1,1,1,1,1,1⟩

def Meter.shares : Meter → ℕ
  | .opened u _ => u.shares
  | _ => 0

def measure {β : Type} (w : Wallet Q β) (k : ℕ) (encode : β → Word)
    (C : Local) (z : ℕ) (src : Source (Symbol Q M)) (cell : Entry Q M) : Option Meter :=
  if cell.live then
    match cell.frame.mark with
    | none => some (.skip 3)
    | some v =>
      let path := D1Path.seek cell.frame.out.root v
      match path.here with
      | .fork .. | .leaf (.inr _) => none
      | .leaf (.inl id) =>
        let probe := w.scan k id
        match probe.1 with
        | none => some (.expired path.down probe.2)
        | some sk =>
          (walk C z src v ((sk.map encode).getD []) path.stack).map fun result ↦
            Meter.opened ⟨result,path.down,1⟩ probe.2
  else some (.skip 2)

def Device.inspect (dev : Device Q M (P z).PK (P z).SK (Bits (bits z)))
    (W : Wire P) (C : Local) (encode : (P z).SK → Word)
    (nm : Label M) (k : ℕ) : Option Meter :=
  match dev.names.find nm with
  | none => some (.skip 1)
  | some id =>
    match dev.records.entry id with
    | none => some (.skip 2)
    | some cell => measure dev.privateKeys (min k Q) encode C z
        (source W z dev.records.packets.cache id.val) cell

theorem three_reads {β : Type} (w : Wallet Q β) (k id : ℕ)
    (success : (w.scan k id).1 ≠ none) :
    (w.scan k id).2 = 3 := by
  dsimp only [Wallet.scan] at success ⊢
  cases hd : get w.tags id with
  | none => rw [hd] at success; contradiction
  | some p =>
    rw [hd] at success
    simp only [D1Ring.pointerCode,D1Ring.run,D1Ring.seek,D1Ring.Result.rd] at success ⊢
    split
    · rfl
    rename_i stale
    rw [ite_eq_right stale] at success
    contradiction

theorem meter_success {u : Run} (ok : Exact u v n) :
    (Meter.opened u 3).blocks = namedCost u := by
  rw [Meter.blocks,namedCost,charged,ok.weighted,ok.weighted]
  dsimp only
  omega

end BeeKEMVariants.Dynamic.D1Access
