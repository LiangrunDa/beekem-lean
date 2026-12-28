module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (finite finite_preserving)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

abbrev trials (S : Setup P bits) (m q : Nat → Nat) :=
  Oracle.RandomBits.reserve S.T bits m q (Varying.height q)

def width (S : Setup P bits) (m q : Nat → Nat) (z : Nat) :=
  Nat.clog 2 (trials S m q z).width

theorem width_pow (S : Setup P bits) (m q : Nat → Nat) (z : Nat) :
    2 ^ width S m q z = (trials S m q z).width := by
  obtain ⟨a,ha⟩ := Phase.Private.Binary.dyadic S m q (Varying.height q) z
  have size : (trials S m q z).width =
      S.T.width m q (Varying.height q) z * (2 ^ bits z) ^ (q z + 1) * 2 ^ bits z *
        ((2 ^ bits z) ^ Varying.height q z) ^ (q z + 1) := rfl
  simp only [width,size,ha,← pow_mul,← pow_add,Nat.clog_pow 2 _ (by decide)]

theorem width_time (p : Inputs S W m q r) :
    ComputableInPolyTime (width S m q) encUnary encUnary :=
  binary_clog_two.comp p.reserve.size

def side (S : Setup P bits) (m q : Nat → Nat) (z : Nat) (j : Fin (2 ^ width S m q z)) :
    Plain.Tapes P bits m q (Varying.height q) z :=
  (trials S m q z).get (j.cast (width_pow S m q z))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem side_law (S : Setup P bits) (m q : Nat → Nat) (z : Nat) :
    MeasurePreserving (side S m q z) (finite (Fin (2 ^ width S m q z)))
      (Plain.inputs m q (Varying.height q) S.S bits z).side := by
  have law := Oracle.RandomBits.reserve_law bits m q (Varying.height q) S.law S.independent z
  exact MeasurePreserving.comp law (finite_preserving (finCongr (width_pow S m q z)))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
