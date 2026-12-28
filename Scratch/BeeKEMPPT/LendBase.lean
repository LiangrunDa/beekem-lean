module

public import Proofs.BeeKEM.PPT.Frontier.GroupedFinal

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

namespace Lend

open Neighborhood (Coord Sub value)
open Copies (Bank bank)

variable {P : Suite} {n m q h : Nat}

def restrict (F : Mask m q) (fill : P.SK) (u : Bank P m q) : Bank P m q :=
  fun a ↦ if value F a then fill else u a

def funds (F : Mask m q) (hh : 0 < h) (fill : P.SK) (x : Draw P m q h) : Bank P m q :=
  restrict F fill (bank hh x)

abbrev Family (P : Suite) (n m q : Nat) :=
  Bank P m q → Derived.Tagged P n m q

variable (F : Mask m q) (M : Profile m q) (test : Transcript (User m) → Bool)
    (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Family P n m q) (pad : Bits n) (i j : Wide.Slot q) (b : Bool)
    (enc : P.DK → Bits n)

def full (s : Nat) (w : Plain.Reserve P n m q h) : Bool :=
  Levels.full M test hh g fill k (A (funds F hh fill w.1.1.1)) pad i b s w

def flexCell : Flex.Delivery P (Plain.Reserve P n m q h) n h (count m q h) where
  fill := fill
  observe pool w aux vs d :=
    (Levels.flexCell M test hh fill k (A (funds F hh fill w.1.1.1)) pad i j b enc).observe
      pool w aux vs d

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def prob (S : Sources P Unit) (s : Nat) : ℝ :=
  (Plain.reserve S n m q h).real {w | full F M test hh g fill k A pad i b s w = true}

end Lend

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
