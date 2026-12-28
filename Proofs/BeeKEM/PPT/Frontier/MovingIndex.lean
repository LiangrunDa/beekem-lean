module

public import Proofs.BeeKEM.PPT.Frontier.MovingPrint
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Moving

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q L r}

local notation "H" => Varying.height q
local notation "N" => size L H
variable (p : Inputs S W m q r) (u : Printed G)

open Layers (Locates)
include p u in
theorem size_time : ComputableInPolyTime N encUnary encUnary :=
  unary_mul' u.count (unary_add' p.size.height (.const 1))

include u p in
theorem decoded :
    ComputableInPolyTime (decode q r N) encoding cellEnc := by
  let code := encProd (encProd encUnary encUnary) (encProd encNat encBool)
  have x := ComputableInPolyTime.fst code encBits
  have z := x.fst'.fst'
  have ix := x.snd'.fst'
  have n := unary_add' (p.size.queries.comp z) (.const 1)
  have l := (size_time p u).comp z
  have block := unary_to_binary.comp (unary_mul' n l)
  have row := binary_div' ix (unary_to_binary.comp n)
  have j := binary_min_unary' n (binary_mod' ix (unary_to_binary.comp n))
  have tape := (Source.low_at p.size.privateBits).comp (z.prod (binary_div' row block))
  have sub := binary_mod' row block
  have i := binary_min_unary' n (binary_div' sub (unary_to_binary.comp l))
  have a := binary_min_unary' l (binary_mod' sub (unary_to_binary.comp l))
  have b := (unary_le' j i).ite_decide x.snd'.snd' (.const false)
  exact (((x.fst'.prod tape).prod i).prod a).prod
    ((j.prod b).prod (ComputableInPolyTime.snd code encBits))

include p u in
theorem position_time :
    ComputableInPolyTime (Fields.Layers.width (Fields.Layers.rowCount q N r) q) encUnary encNat := by
  have n := unary_add' p.size.queries (.const 1)
  have count := binary_two_pow.comp p.size.privateBits
  exact binary_mul' (binary_mul' count (unary_to_binary.comp (unary_mul' n (size_time p u))))
    (unary_to_binary.comp n)

def zAt (x : Cell) : Nat := x.1.1.1.1.1
def height (q : Nat → Nat) (x : Cell) : Nat := Varying.height q (zAt x)
def depth (q : Nat → Nat) (x : Cell) := x.1.2 % (height q x+1)
def name (q : Nat → Nat) (x : Cell) : Label := (x.1.1,x.1.2 / (height q x+1))

abbrev cellR := (Nat × Bool) × Word
def cellREnc := encProd (encProd encUnary encBool) encBits
theorem label_time : ComputableInPolyTime (fun x : Cell ↦ x.1) cellEnc labelEnc :=
  ComputableInPolyTime.fst labelEnc cellREnc

theorem rest_time : ComputableInPolyTime (fun x : Cell ↦ x.2) cellEnc cellREnc :=
  ComputableInPolyTime.snd labelEnc cellREnc

theorem card_time : ComputableInPolyTime (fun x : Cell ↦ x.1.1) cellEnc cardEncoding :=
  label_time.fst'

theorem zAt_time : ComputableInPolyTime zAt cellEnc encUnary :=
  card_time.fst'.fst'.fst'

include p in
theorem height_time : ComputableInPolyTime (height q) cellEnc encUnary :=
  p.size.height.comp zAt_time

include p in
theorem depth_time : ComputableInPolyTime (depth q) cellEnc encUnary :=
  unary_mod' label_time.snd' (unary_add' (height_time p) (.const 1))

include p in
theorem name_time : ComputableInPolyTime (name q) cellEnc labelEnc :=
  card_time.prod (unary_div' label_time.snd' (unary_add' (height_time p) (.const 1)))

abbrev index (t : Seat m q r) (a : Fin (size L H t.z)) :=
  (finProdFinEquiv.symm a : Fin (L t.z) × Fin (H t.z + 1))

theorem depth_value (t : Seat m q r) (a : Fin (size L H t.z)) (w : Word) :
    depth q (Fields.Layers.address t a w) = (index t a).2.val := rfl

theorem name_value (t : Seat m q r) (a : Fin (size L H t.z)) (w : Word) :
    name q (Fields.Layers.address t a w) = (card t,(index t a).1.val) := rfl

include p u in
theorem locations :
    Locates q (Fields.Layers.rowCount q N r) (fun z k ↦ combine (site (batch G H z k))) := by
  refine ⟨fun x ↦
    let y := decode q r N ((x.1,x.2,false),[])
    (y.2.1.1,depth q y), ?_, ?_⟩
  · let params := encProd encUnary encUnary
    have zk := ComputableInPolyTime.fst params encNat
    have ix := ComputableInPolyTime.snd params encNat
    have y := (decoded p u).comp ((zk.prod (ix.prod (.const false))).prod (.const []))
    exact (rest_time.fst'.fst'.comp y).prod ((depth_time p).comp y)
  · intro z k ix
    dsimp only
    rw [decode_value (m := m) z k ix false []]
    rfl

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
