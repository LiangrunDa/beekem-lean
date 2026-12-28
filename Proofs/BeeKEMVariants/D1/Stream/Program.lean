module

public import Proofs.BeeKEMVariants.D1.Stream.Channel

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open D1Port

def packetBits (v : Controller.Packet Word Word) : Word :=
  let side := fun i ↦ D1Exec.optional (fun p : Word × Word ↦ pair p.1 p.2) (v.boxes i)
  pair (D1Exec.optional id v.recipient) (pair (side false) (side true))

def entryBits (e : Entry M Word Word) :=
  entryWord e.id (eventCode e.event) (viewCode e.past)
    (encList encBits (e.patch.map fun i ↦ item i.1 (packetBits i.2)))

def snapshotBits (v : Snapshot M Word Word Word) :=
  snapshotWord (viewCode v.seen) v.count (encList encBits (v.history.map entryBits))
    (encList encBits (v.held.map fun i ↦ item i.1 (D1Exec.optional id i.2)))

def bitsOf : Reply M Word Word Word → Word
  | .ready => ready
  | .denied => denied
  | .created u => created u.val
  | .published n e => published n (entryBits e)
  | .delivered i => delivered i
  | .snapshot v => snapshot (snapshotBits v)
  | .read y => read (D1Exec.optional id y)

def program (a : Machine.Program) (z l : ℕ) (tape : Word) :
    Client (l+1) Word Word Word Machine.Cell where
  init := Machine.beginAt a (bootWord z tape)
  move := Machine.decideAt a l
  react s y := Machine.next a s (bitsOf y)

variable (S : Setup P bits) (W : Wire P) (z : ℕ)

theorem packetBits_eq {n : ℕ} (v : Controller.Packet (P z).PK (Bits n)) :
    packetBits (D1Wire.render (W.pk z) List.ofFn v) = D1Exec.packetCode W z v := by
  simp only [packetBits,D1Wire.render,D1Exec.packetCode]
  cases v.recipient <;> cases v.boxes false <;> cases v.boxes true <;> rfl

theorem entryBits_eq (e : Entry M (P z).PK (Bits (bits z))) :
    entryBits (entry W z e) = D1Port.entryCode W z e := by
  simp only [entryBits,entry,D1Port.entryCode,D1Port.patchCode,D1Wire.represent,List.map_map,
    Function.comp_def,packetBits_eq]

theorem option_eq {α : Type} (f : α → Word) (a : Option α) :
    D1Exec.optional id (a.map f) = D1Exec.optional f a := by cases a <;> rfl

theorem snapshotBits_eq (v : Snapshot M (P z).PK (P z).SK (Bits (bits z))) :
    snapshotBits (picture S W z v) = D1Port.snapshotCode S W z v := by
  simp only [snapshotBits,picture,D1Port.snapshotCode,D1Port.historyCode,D1Port.heldCode,wallet,List.map_map,
    Function.comp_def,entryBits_eq,option_eq]

theorem bitsOf_eq (y : Reply M (P z).PK (P z).SK (Bits (bits z))) :
    bitsOf (responseWord S W z y) = D1Port.replyCode S W z y := by
  cases y <;> simp only [responseWord,bitsOf,D1Port.replyCode,entryBits_eq,snapshotBits_eq,option_eq]

structure Simulates (c : Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (d : Client M Word Word Word A) : Prop where
  init : d.init = c.init
  move : d.move = c.move
  react : ∀ i y, d.react i (responseWord S W z y) = c.react i y

theorem simulates (a : Machine.Program) (l : ℕ) (tape : Word) :
    Simulates S W z (D1Port.client S W a z l tape) (program a z l tape) := by
  refine ⟨rfl,rfl,?_⟩
  intro i y
  simp only [program,D1Port.client,bitsOf_eq]

end BeeKEMVariants.Dynamic.Stream
end
