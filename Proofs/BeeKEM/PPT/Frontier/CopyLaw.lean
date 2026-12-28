module

public import Proofs.BeeKEM.PPT.Frontier.CopyMix

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

variable {m q h n : Nat} {P : Suite} {K : Keys P} {x y : Draw P m q h}
    {hh : 0 < h} {c : Coord m q}

open MeasureTheory

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

def mapped_output (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (k : Nat)
    (B : Draw P m q h → Player P n m) (pad : Bits n) (b : Bool) (R : Profile m q)
    (s : Plain.Reserve P n m q h) :=
  let x := Levels.adjust R s.1.1.1
  Screen.view (generate m q h hh K e) f k (B x) x
    (ReadTree.cut (FlexEnd.At.cut (offset q b) b) (Position.extend s.1.1.2 pad))

theorem mapped_law (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (k : Nat)
    (B : Draw P m q h → Player P n m) (pad : Bits n) (b : Bool) (R : Profile m q)
    (S : Sources P Unit) (lim : ∀ x, Game.QueryBound (B x) (q+1)) :
    (law (draws S m q h) (uniform n)).real
      ((generate m q h hh K e).derivedEvent f B k b) =
      (Plain.reserve S n m q h).real {s | Game.Accept k true (mapped_output hh K e f k B pad b R s)} := by
  let D := generate m q h hh K e
  let μ := draws S m q h
  let ν := Position.block (uniform n) (q+1)
  let i := offset q b
  let c := FlexEnd.At.cut i b
  let F := {w : Draw P m q h × Position.Prefix (Bits n) (q+1) |
    Game.Accept k true (Screen.view D f k (B w.1) w.1
      (ReadTree.cut c (Position.extend w.2 pad)))}
  have drop : MeasurePreserving Prod.fst (Plain.reserve S n m q h) (sideLaw S n m q h) :=
    measurePreserving_fst
  have fst : MeasurePreserving Prod.fst (sideLaw S n m q h) (μ.prod ν) :=
    measurePreserving_fst
  have keep := (Levels.adjust_preserving R S h).prod (MeasurePreserving.id ν)
  have read := (MeasurePreserving.id μ).prod (Position.restrict_preserving (uniform n) (q+1))
  have start : (law μ (uniform n)).real (D.derivedEvent f B k b) =
      (law μ (uniform n)).real (Position.stage (D.derivedView f B k)
        (Game.Accept k true) c) := by
    cases b with
    | true => rw [Data.derived_first]; rfl
    | false => rw [Measure.real, Data.derived_last D f B k μ lim]; rfl
  rw [start]
  have pre : Position.stage (D.derivedView f B k) (Game.Accept k true) c =
      Prod.map id (Position.restrict (q+1)) ⁻¹' F := by
    ext w
    have le : c ≤ q+1 := by
      have := i.isLt
      unfold c FlexEnd.At.cut
      split <;> omega
    have same : ReadTree.cut c (Position.extend (Position.restrict (q+1) w.2) pad) =
        ReadTree.cut c w.2 :=
      ReadTree.cut_prefix (fun j hj ↦ Position.read_prefix _ _ _ j (hj.trans_le le))
    simp only [F,Position.stage,Set.mem_ofPred_eq,Set.mem_preimage,Prod.map,id_eq,same]
    rfl
  rw [pre]
  have meas : NullMeasurableSet F (μ.prod ν) := (Set.to_countable F).measurableSet.nullMeasurableSet
  exact (read.measureReal_preimage meas).trans
    ((keep.comp (fst.comp drop)).measureReal_preimage meas).symm

def readout (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (B : Draw P m q h → Player P n m) (pad : Bits n) (b : Bool) (R : Profile m q)
    (s : Plain.Reserve P n m q h) :=
  mapped_output hh K e Data.unchanged k B pad b R s

theorem event_law (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (B : Draw P m q h → Player P n m) (pad : Bits n) (b : Bool) (R : Profile m q)
    (S : Sources P Unit) (lim : ∀ x, Game.QueryBound (B x) (q+1)) :
    (law (draws S m q h) (uniform n)).real
      ((generate m q h hh K e).derivedEvent Data.unchanged B k b) =
      (Plain.reserve S n m q h).real {s | Game.Accept k true (readout hh K e k B pad b R s)} :=
  mapped_law hh K e Data.unchanged k B pad b R S lim

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
