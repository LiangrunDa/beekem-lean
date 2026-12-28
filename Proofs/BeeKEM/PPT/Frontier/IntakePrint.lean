module

public import Proofs.BeeKEM.PPT.Frontier.IntakeFast

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (Seat card decode_value splitRow rowCount)

variable {P : Nat → Suite} {bits m q r s L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {Y : Signal P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "N" => Moving.size L H
local notation "R" => Layers.width (rowCount q N r) q

def slotAt (q r L : Nat → Nat) (x : Location) := (readCell q r L x).2.1.1

def chooseAt (L : Nat → Nat) (u : Fast W Y) (x : Location × Word × Word) :=
  u.read ((readCell q r L x.1).1.1,x.2)

def pickAt (v : Moving.Printed G) (x : Location × Word) : Word :=
  let y := Moving.name q (readCell q r L x.1)
  v.initial (((y.1.1.1,x.2 ++ y.1.1.2),y.1.2),y.2)

theorem slotAt_time (p : Inputs S W m q r) (v : Moving.Printed G) :
    ComputableInPolyTime (slotAt q r L) locEncoding encUnary :=
  Moving.rest_time.fst'.fst'.comp (readCell_time p v)

theorem chooseAt_time (p : Inputs S W m q r) (v : Moving.Printed G) (u : Fast W Y) :
    ComputableInPolyTime (chooseAt L u) (encProd locEncoding (encProd encBits encBits)) encBits := by
  let pair := encProd encBits encBits
  have x := (readCell_time p v).comp (ComputableInPolyTime.fst locEncoding pair)
  exact u.time.comp ((Moving.card_time.comp x).prod (ComputableInPolyTime.snd locEncoding pair))

theorem pickAt_time (p : Inputs S W m q r) (v : Moving.Printed G) :
    ComputableInPolyTime (pickAt v) (encProd locEncoding encBits) encBits := by
  have x := (readCell_time p v).comp (ComputableInPolyTime.fst locEncoding encBits)
  have y := (Moving.name_time p).comp x
  have tape := bitsAppend (ComputableInPolyTime.snd locEncoding encBits) y.fst'.fst'.snd'
  exact v.initTime.comp (((y.fst'.fst'.fst'.prod tape).prod y.fst'.snd').prod y.snd')

theorem slotAt_value (z k : Nat) (x : Fin (R z)) :
    slotAt q r L ((z,k),x.val) = ((actual S Y G U z k).slot x).val := by
  simp only [slotAt, readCell, decode_value (m := m) z k x false []]
  rfl

theorem chooseAt_value (u : Fast W Y) (z k : Nat) (x : Fin (R z))
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK) :
    chooseAt L u (((z,k),x.val),publicCode W z ids,publicCode W z pk) =
      toss (r := s) (z := z) ((actual S Y G U z k).choose x ids pk) := by
  simp only [chooseAt, readCell, decode_value (m := m) z k x false []]
  let pair := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
  let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
  exact u.value ⟨z,k,y.1,y.2.1,pair.2,false⟩ ids pk

theorem pickAt_value (v : Moving.Printed G) (z k : Nat) (x : Fin (R z)) (d : Fin (2 ^ s z)) :
    pickAt v (((z,k),x.val),toss (r := s) (z := z) d) =
      List.ofFn ((actual S Y G U z k).pick d x) := by
  simp only [pickAt, readCell, decode_value (m := m) z k x false [], Moving.name, card,
    Notice.toss_join]
  let pair := (finProdFinEquiv.symm x : Fin (rowCount q N r z) × Wide.Slot (q z))
  let y := (splitRow pair.1 : Fin (Phase.Private.count r z) × Wide.Slot (q z) × Fin (N z))
  let t : Seat m q (Extra.width r s) := ⟨z,k,Extra.join r s z (y.1,d),y.2.1,pair.2,false⟩
  exact v.initValue t (finProdFinEquiv.symm y.2.2 : Fin (L z) × Fin (H z + 1)).1

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
