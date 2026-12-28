module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseTotal
public import Proofs.BeeKEMVariants.D1.Machine.RingReceipt
public import Proofs.BeeKEMVariants.D1.Tables.MaintainedModel

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Ring

variable {α β : Type} {k i j Q : ℕ}

def strip (s : State (ℕ × α)) : State α :=
  ⟨s.head,fun i ↦ (s.cells i).map (fun u ↦ (u.1,u.2.2))⟩

theorem strip_valid {s : State (ℕ × α)} {xs : List (ℕ × α)} (ok : Valid k s xs) :
    Valid k (strip s) (xs.map Prod.snd) := by
  refine ⟨ok.length.trans (List.length_map _).symm,ok.shape,?_,?_⟩
  · intro i hi
    dsimp only [strip]
    rw [ok.outside i hi]
    rfl
  intro d hd lt
  have lo : d < xs.length := by simpa using hd
  simp only [strip,ok.inside d lo lt,List.getElem_map,List.length_map,Option.map_some]

theorem strip_push (s : State (ℕ × α)) (k j : ℕ) (a : α) :
    strip (push k s (j,a)) = push k (strip s) a := by
  cases k with
  | zero => rfl
  | succ k =>
    dsimp only [strip,push]
    congr 1
    funext i
    by_cases he : i = s.head.cursor
    · subst i
      simp
    simp [wipe,he]
    split <;> simp [he]

theorem strip_deref (s : State (ℕ × α)) (k : ℕ) (u : Pointer) :
    deref k (strip s) u = (deref k s u).map Prod.snd := by
  dsimp only [deref,strip]
  split
  · cases s.cells u.slot with
    | none => rfl
    | some p =>
      dsimp only [Option.map_some,Option.bind_some]
      split <;> rfl
  rfl

structure Wallet (Q : ℕ) (β : Type) where
  ring : State (Option β)
  tags : Array (Option Pointer)

def Wallet.blank (Q : ℕ) (β : Type) : Wallet Q β :=
  ⟨D1Ring.empty,Array.replicate Q none⟩

def Wallet.write (w : Wallet Q β) (k : ℕ) (id : Fin Q) (sk : β) : Wallet Q β :=
  let p := ticket w.ring
  let t := D1Ring.run (register k (some sk)) w.ring
  ⟨t.state,w.tags.setIfInBounds id.val (some p)⟩

def Wallet.scan (w : Wallet Q β) (k id : ℕ) : Option (Option β) × ℕ :=
  match D1Traverse.get w.tags id with
  | none => (none,1)
  | some p =>
    let t := D1Ring.run (pointerCode k p) w.ring
    (t.value,1+t.reads)

def Wallet.read (w : Wallet Q β) (k : ℕ) (encode : β → Word) (id : ℕ) : Option Word :=
  (w.scan k id).1.map (fun a ↦ (a.map encode).getD [])

theorem scan_cost (w : Wallet Q β) (k id : ℕ) :
    (w.scan k id).1 = (D1Traverse.get w.tags id).bind (deref k w.ring) ∧
      (w.scan k id).2 ≤ 3 := by
  dsimp only [Wallet.scan]
  cases D1Traverse.get w.tags id with
  | none => exact ⟨rfl,show 1 ≤ 3 by decide⟩
  | some p =>
    obtain ⟨_,value,reads,_⟩ := (pointer_cost k w.ring p).correct
    exact ⟨value,Nat.add_le_add_left reads 1⟩

end BeeKEMVariants.Dynamic.D1Access
