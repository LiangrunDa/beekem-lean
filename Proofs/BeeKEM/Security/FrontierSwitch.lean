module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierPlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Transfer.Output

open MeasureTheory IdealSecret
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {u v r : Many.Test m q}
    (pq : PolyBound q) (p : Nat → Bool)
    (left : Sub (active u (fun z ↦ p z = true)) v)
    (right : Sub (active u (fun z ↦ p z = false)) r)
include pq p left right

theorem flex_switch (one : FlexTarget hh S v) (two : FlexTarget hh S r) :
    FlexTarget hh S u := by
  refine flex_partition pq (fun z ↦ p z = true) (left.flex pq one) ?_
  simpa only [Bool.not_eq_true] using right.flex pq two

theorem raw_switch (one : RawTarget hh S v) (two : RawTarget hh S r) :
    RawTarget hh S u := by
  refine raw_partition pq (fun z ↦ p z = true) (left.raw pq one) ?_
  simpa only [Bool.not_eq_true] using right.raw pq two

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Transfer.Output
