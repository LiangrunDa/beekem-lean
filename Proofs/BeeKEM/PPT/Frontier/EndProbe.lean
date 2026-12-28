module

public import Proofs.BeeKEM.PPT.Frontier.EndClient
public import Proofs.BeeKEM.PPT.Frontier.EndMask
public import Proofs.BeeKEM.PPT.Frontier.EndCount
public import Proofs.BeeKEM.PPT.Frontier.EndDag
public import Proofs.BeeKEM.PPT.Frontier.FairFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
open Phase.Learning
open Select.Meter (Actor)
open Lottery.Retry (mean mean_const)
open scoped ENNReal
open Phase.Traffic
open Lottery.AddressSampler (rank)
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace EndClient

open Inspect FairRows

variable {P : Nat → Suite} {bits m q r d : Nat → Nat} {S : Setup P bits}

def sieve (m q d : Nat → Nat) : Code := fun u ↦
  let z := u.1.1
  let a := u.1.2
  let dg := left u.2
  let log := left (right u.2)
  canCover (m z) (q z) a dg log &&
    decide (2^(selectedCount (FairRows.width (m z) (q z)) (forceBit (m z) (q z) a dg log)) ≤ d z)

theorem sieve_fast (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    Fast (sieve m q d) := by
  let src := encProd (encProd encUnary encUnary) encBits
  have self := ComputableInPolyTime.id' (encIn := src)
  have z := self.fst'.fst'
  have k := self.fst'.snd'
  have hm := sz.members.comp z
  have hq := sz.queries.comp z
  have dg := left_time self.snd'
  have log := left_time (right_time self.snd')
  have par := ComputableInPolyTime.fst src encUnary
  have i := ComputableInPolyTime.snd src encUnary
  have need := forceBit_time (hm.comp par) (hq.comp par) (k.comp par)
    (dg.comp par) (log.comp par) i
  have num := selectedCount_time (p := fun u : (Nat × Nat) × Word ↦
    forceBit (m u.1.1) (q u.1.1) u.1.2 (left u.2) (left (right u.2)))
    ((fairWidth_time sz).comp z) need
  exact bool_and' (canCover_time hm hq k dg log) (twoPowWithin_time num (time.comp z))

theorem sieve_iff (d : Nat → Nat) (z k : Nat) (t : Transcript (User (m z)))
    (ok : DagBound (q z) t.dag) :
    (test m q (sieve m q d) z k t).value = true ↔ FairRows.Fits (q z) k (d z) t := by
  simp only [test,sieve,reportCode,left_pair,right_pair,Bool.and_eq_true,
    decide_eq_true_eq, canCover_iff k t ok,
    selectedCount_value _ _ (forceBit_iff k t ok), FairRows.Fits]

end EndClient

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
