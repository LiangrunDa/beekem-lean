module

public import Proofs.BeeKEM.PPT.Frontier.Batch

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)
open Flex.Machine (Address)
open Oracle Oracle.RandomBits
open ComputableInPolyTime

variable {P : Nat → Suite} {bits m q r Q n : Nat → Nat}
    {X : Nat → Type} {G : ∀ z, Generator (X z)} {S : Setup P bits} {W : Wire P}

open OneKey.Meter (assemble assemble_value Input peer key)

def runKey (c : Local) (f : Step) : Step :=
  fun x ↦
    let data := unpair x.2
    let selected := unpair data.2
    let tape := unpair selected.2
    let tables := unpair tape.2
    let fresh := unpair tables.2
    let view := assembleWords c ((x.1.1.1,ofBits selected.1),
      (x.1.2,(unpair tables.1).2,fresh.1))
    f ((x.1.1,frame (fresh.2,view.2)),frame (data.1,frame (tape.1,view.1)))

theorem runKey_time {c : Local} {f : Step} (time : LocalTime c) (tf : StepTime f) :
    StepTime (runKey c f) := by
  let params := encProd encUnary encUnary
  let front := encProd params encBits
  have head := ComputableInPolyTime.fst front encBits
  have zk := (ComputableInPolyTime.fst params encBits).comp head
  have z := (ComputableInPolyTime.fst encUnary encUnary).comp zk
  have y := (ComputableInPolyTime.snd params encBits).comp head
  have data := unpair_time.comp (ComputableInPolyTime.snd front encBits)
  have selected := unpair_time.comp data.snd'
  have tape := unpair_time.comp selected.snd'
  have tables := unpair_time.comp tape.snd'
  have fresh := unpair_time.comp tables.snd'
  have addr := z.prod (bitsToNat.comp selected.fst')
  have keys := y.prod ((unpair_time.comp tables.fst').snd'.prod fresh.fst')
  have view := (assembleWords_time time).comp (addr.prod keys)
  have publicPart := frame_time.comp (tape.fst'.prod view.fst')
  have randomPart := frame_time.comp (fresh.snd'.prod view.snd')
  unfold StepTime at tf
  exact tf.comp ((zk.prod randomPart).prod (frame_time.comp (data.fst'.prod publicPart)))

variable {p : Inputs S W m q r} {src : Source G} {F : BatchKey P X n}

private theorem key_value (p : Inputs S W m q r) (src : Source G)
    (pos : ComputableInPolyTime Q encUnary encNat) (hn : ComputableInPolyTime n encUnary encUnary)
    (f : Step) (z k : Nat) (a : Address) (i : Nat)
    (t : Batch.Tape (P z) (X z) (n z)) (y : Input (P z)) :
    runKey p.program f (((z,k),Wire.keyInput S W frame z y),
      (p.shared pos src hn).code z (a,i,t)) =
      f (((z,k),extras p z t.2.2.2 (key i t y)),
        localInput src W z a t.1 ⟨y.focus,peer i t y⟩) := by
  let peers := encList encBits (List.ofFn fun j ↦
    frame (W.pk z (t.2.1.2 j).1,message S z (t.2.1.2 j).2))
  let ideal := encList encBits (List.ofFn fun j ↦ List.ofFn (S.enc z (t.2.2.1 j)))
  let coins := encList encBits (List.ofFn fun j ↦ p.coin.code z (t.2.2.2 j))
  let focus := frame (W.pk z t.2.1.1.1,message S z t.2.1.1.2)
  let tape := frame (src.code z t.1,frame (frame (focus,peers),frame (ideal,coins)))
  change runKey _ _ (((z,k),Wire.keyInput S W frame z y),
    frame (frame (encNat a.1,encNat a.2),frame (encNat i,tape))) = _
  have di : ofBits (encNat i) = i := Decoder.nat.decode_enc i
  simp only [runKey, tape, unpair_frame, di, peers, ideal, assembleWords_value p.good.share z _ i t y]
  rfl

theorem KeyBatch.single
    (work : KeyBatch p src F) (pos : ComputableInPolyTime Q encUnary encNat)
    (hn : ComputableInPolyTime n encUnary encUnary) (nonempty : ∀ z, 0 < n z)
    (empty : ∀ _ : Nat, Nat → Address → Bool) :
    KeyWork (p.shared pos src hn) (Wire.keyInput S W frame)
      (fun z k x b ↦ assemble x.2.1 x.2.2 b (empty z k x.1)
        (fun y u ↦ F z k x.1 x.2.2.1 y x.2.2.2.2.2 u)) := by
  obtain ⟨f,time,ok⟩ := work
  refine ⟨runKey p.program f,runKey_time p.good.time time,?_⟩
  intro z k j y
  have lt := key_position S G Q (Varying.height q) n z (nonempty z) j
  rw [assemble_value,ite_eq_left lt,key_value]
  exact ok _ _ _ _ _ _ _

end Proofs.BeeKEM.Security.PPT.Frontier
