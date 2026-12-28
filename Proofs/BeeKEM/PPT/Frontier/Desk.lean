module

public import Proofs.BeeKEM.PPT.Frontier.SearchValue
public import Proofs.BeeKEM.PPT.Frontier.CellWork

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private.Window
open Lottery.AddressSampler (rank)
variable {L w : Nat → Nat} {σ : Nat → Type}
    {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

open Pack
open Pack.Keyed (Policy)

abbrev ReplayInput := CellInput × MaskCode
def replayEncoding := encProd cellEncoding maskEncoding
def logEncoding := encProd cellEncoding encBits

def rowId (x : CellInput) : Nat := x.1.2.1.1
def slotId (x : CellInput) : Nat := x.1.2.1.2

theorem rowId_time : ComputableInPolyTime rowId cellEncoding encUnary := by
  let head := encProd (encProd encUnary encUnary) encBits
  let pos := encProd (encProd encUnary encUnary) encBool
  exact (ComputableInPolyTime.fst (encProd head pos) encBits).snd'.fst'.fst'

theorem slotId_time : ComputableInPolyTime slotId cellEncoding encUnary := by
  let head := encProd (encProd encUnary encUnary) encBits
  let pos := encProd (encProd encUnary encUnary) encBool
  exact (ComputableInPolyTime.fst (encProd head pos) encBits).snd'.fst'.snd'

structure Desk where
  start : (CellInput × Nat) × Nat → Bool
  decideRow : ((CellInput × Word) × Nat) × Nat → Bool
  valid : (CellInput × Word) × MaskCode → Bool
  pass : CellInput × Word → Bool
  replay : ReplayInput → Word

structure Desk.Time (d : Desk) : Prop where
  start : ComputableInPolyTime d.start (encProd requestEncoding encUnary) encBool
  decideRow : ComputableInPolyTime d.decideRow
    (encProd (encProd logEncoding encUnary) encUnary) encBool
  valid : ComputableInPolyTime d.valid (encProd logEncoding maskEncoding) encBool
  pass : ComputableInPolyTime d.pass logEncoding encBool
  replay : ComputableInPolyTime d.replay replayEncoding encBits

namespace Desk

variable (d : Desk)

def select (m q : Nat → Nat) (x : CellInput) (log : Word) (i : Nat) : MaskCode :=
  let z := x.1.1.1.1
  (bitTab (m z + 1) fun u ↦ d.start ((x,i),u),
    bitTab (q z + 1) fun s ↦ d.decideRow (((x,log),i),s))

def prior (m q : Nat → Nat) (x : CellInput) (log : Word) : Bool :=
  allBelow (rowId x) fun i ↦ !d.valid ((x,log),d.select m q x log i)

def done (m q : Nat → Nat) (x : CellInput) (a : MaskCode) (log : Word) : Bool :=
  let pick := d.select m q x log (rowId x)
  readBit a.2 (slotId x) &&
    (d.pass (x,log) && (d.prior m q x log && (d.valid ((x,log),pick) && decide (a = pick))))

def checks (m q : Nat → Nat) : Checks where
  first x := d.start ((x.1,rowId x.1),x.2)
  row x := d.decideRow (((x.1.1,d.replay (x.1.1,x.2)), rowId x.1.1),x.1.2)
  accept x := d.done m q x.1 x.2 (d.replay x)

variable {d}

theorem Time.select (time : d.Time) (s : Sizes S m q r) :
    ComputableInPolyTime (fun x : (CellInput × Word) × Nat ↦ d.select m q x.1.1 x.1.2 x.2)
      (encProd logEncoding encUnary) maskEncoding := by
  let base := encProd logEncoding encUnary
  have a := ComputableInPolyTime.fst logEncoding encUnary
  have z := Checks.sizeInput.comp a.fst'
  have w := ComputableInPolyTime.fst base encUnary
  have u := ComputableInPolyTime.snd base encUnary
  have i := ComputableInPolyTime.snd logEncoding encUnary
  have context := ((a.fst'.prod i).comp w).prod u
  exact (bitTab_time (f := fun x j ↦ d.start ((x.1.1,x.2),j)) (unary_add' (s.members.comp z) (.const 1))
    (time.start.comp context)).prod
    (bitTab_time (f := fun x j ↦ d.decideRow (x,j)) (unary_add' (s.queries.comp z) (.const 1))
      time.decideRow)

theorem Time.prior (time : d.Time) (s : Sizes S m q r) :
    ComputableInPolyTime (fun x : CellInput × Word ↦ d.prior m q x.1 x.2)
      logEncoding encBool := by
  have log := ComputableInPolyTime.fst logEncoding encUnary
  exact allBelow_time (rowId_time.comp (ComputableInPolyTime.fst cellEncoding encBits))
    (bool_not.comp (time.valid.comp (log.prod (time.select s))))

theorem Time.checks (time : d.Time) (s : Sizes S m q r) : (d.checks m q).Time := by
  have head := ComputableInPolyTime.fst cellEncoding encUnary
  have tail := ComputableInPolyTime.snd cellEncoding encUnary
  refine ⟨time.start.comp ((head.prod (rowId_time.comp head)).prod tail),?_,?_⟩
  · have idx := ComputableInPolyTime.fst requestEncoding maskEncoding
    have bits := ComputableInPolyTime.snd requestEncoding maskEncoding
    have log := time.replay.comp (idx.fst'.prod bits)
    exact time.decideRow.comp (((idx.fst'.prod log).prod (rowId_time.comp idx.fst')).prod idx.snd')
  · have x := ComputableInPolyTime.fst cellEncoding maskEncoding
    have a := ComputableInPolyTime.snd cellEncoding maskEncoding
    have log := x.prod time.replay
    have pick := (time.select s).comp (log.prod (rowId_time.comp x))
    have gate := readBit_time.comp (a.snd'.prod (slotId_time.comp x))
    exact bool_and' gate (bool_and' (time.pass.comp log)
      (bool_and' ((time.prior s).comp log)
        (bool_and' (time.valid.comp (log.prod pick)) (a.decide_eq' pick))))

end Desk

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
