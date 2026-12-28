module

public import Proofs.BeeKEM.PPT.Frontier.BeaconSeed
public import Proofs.BeeKEM.PPT.Frontier.BeaconFresh
public import Proofs.BeeKEM.PPT.Frontier.BeaconCode

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Beacon

variable {P : Nat → Suite} {bits m q r s L d N : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open Training (Draws side)
open Lottery.AddressSampler (rank)

open Phase.Private (count)
open Porch (codeMask breadth)
open Classical

open Pilot.Program (Input)

def read (u : Pilot.Runs S W T) (x : Input) : Word :=
  let z := x.1.1.1.1
  if fresh x.2.1.2 then
    freeCode (m z) (u.run (x.1,false,List.replicate (Training.width S m q z) false,
      x.2.1.1,x.2.1.2,x.2.2)).2
  else List.replicate (m z+1) false

theorem read_time (p : Inputs S W m q r) (u : Pilot.Runs S W T) :
    ComputableInPolyTime (read u) Pilot.Program.encoding encBits := by
  have c := ComputableInPolyTime.fst cardEncoding (encProd (encProd encBits encBits) encBits)
  have keys := ComputableInPolyTime.snd cardEncoding (encProd (encProd encBits encBits) encBits)
  have z := c.fst'.fst'.fst'
  have n := p.size.members.comp z
  have len := (Training.width_time p).comp z
  have blank := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate len (.const false))
  have zero := (bits_encList_polyTime encBool).2.comp
    (ComputableInPolyTime.replicate (unary_add' n (.const 1)) (.const false))
  have all := keys.fst'.fst'.prod (keys.fst'.snd'.prod keys.snd')
  have bit : ComputableInPolyTime (fun _ ↦ false) Pilot.Program.encoding encBool := .const false
  have result := u.time.comp (c.prod (bit.prod (blank.prod all)))
  exact (fresh_time.comp keys.fst'.snd').ite (free_time n result.snd') zero

theorem read_value (u : Pilot.Runs S W T) (t : Seat m q r)
    (ids : Wide.Slot (q t.z) → (P t.z).PK) (pk : User (m t.z) → (P t.z).PK)
    (sk : User (m t.z) → (P t.z).SK) :
    read u (card t,(publicCode W t.z ids,publicCode W t.z pk),arr fun j ↦ message S t.z (sk j)) =
      toss (r := breadth m) (z := t.z) (survey S T t.z t.k t.a t.i ids pk sk) := by
  have val := (u.value t false (seed S m q t.z) ids pk sk).2
  rw [seed_word] at val
  unfold read survey mask
  dsimp only
  rw [Porch.codeMask_value]
  have h := fresh_iff W t.z _ pk
  by_cases inj : Function.Injective pk
  · rw [ite_eq_left (h.mpr inj),ite_eq_left inj]
    erw [val,free_value]
    rfl
  rw [ite_eq_right (mt h.mp inj),ite_eq_right inj,List.ofFn_const]
  rfl

theorem efficient (b : Boxes p) (client : FlexClient (channel S W m) W T) :
    Nonempty (Porch.Efficient S W (survey S T)) := by
  obtain ⟨u⟩ := Pilot.runs b client
  exact ⟨unary_add' p.size.members (.const 1),read u,read_time p u,read_value u⟩

end Beacon

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
