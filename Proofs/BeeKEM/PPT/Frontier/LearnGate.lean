module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Batch.Path (diff)
open Lottery.Retry (mean)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits}

def Every {M Q h : Nat} (hh : 0 < h) (k : Nat) (x : Transcript (User M)) : Prop :=
  ∀ i : Wide.Slot Q, Screen.Accept k i.val x → Online.Cuts.Full hh k i x

def gate (m q : Nat → Nat) : Moving.Gate := fun y ↦
  let z := y.1.1.1.1
  let k := y.1.1.1.2
  allBelow (q z + 1) fun i ↦ Inspect.implies (Inspect.targeted (left (right y.2)) i)
    (Ranking.fullDepth (m z) (q z) (Varying.height q z) k i y.2)

theorem gate_fast (sz : Sizes S m q r) : Moving.Gate.Fast (gate m q) := by
  let src := encProd Layers.cardEncoding encBits
  have card := ComputableInPolyTime.fst Layers.cardEncoding encBits
  have par := ComputableInPolyTime.fst src encUnary
  have ix := ComputableInPolyTime.snd src encUnary
  have z := card.fst'.fst'.fst'
  have k := card.fst'.fst'.snd'
  have target := Inspect.targeted_time (left_time (right_time par.snd')) ix
  have full := Ranking.fullDepth_time (sz.members.comp (z.comp par)) (sz.queries.comp (z.comp par))
    (sz.height.comp (z.comp par)) (k.comp par) ix par.snd'
  exact allBelow_time (unary_add' (sz.queries.comp z) (.const 1)) (Inspect.implies_time target full)

theorem gate_iff (m q : Nat → Nat) (z k : Nat) (v : Word) (i : Wide.Slot (q z))
    (x : Transcript (User (m z))) (run : Levels.Replay.RealLog (q z) (Varying.positive q z) k x)
    (hit : Screen.Accept k i.val x) :
    gate m q ((((z,k),v),i.val),reportCode (q z) x) = true ↔ Every (Q := q z) (Varying.positive q z) k x := by
  have marked (j : Wide.Slot (q z)) :
      Inspect.targeted (left (right (reportCode (q z) x))) j.val = true ↔ Screen.Accept k j.val x := by
    rw [reportCode,right_pair,left_pair,Inspect.targeted_iff,Screen.Accept,and_iff_right hit.1]
    simp only [Screen.Marked,Common.Targets,Common.all,true_and]
  simp only [gate,allBelow_iff,Inspect.implies_iff,marked,Every]
  exact forall_congr' fun _ ↦ forall_congr' fun ok ↦ Ranking.fullDepth_iff run ok

def invalid (m q : Nat → Nat) : Levels.Family.PublicEvent m :=
  fun z k x ↦ Game.Accept k true x ∧ ¬ Every (Q := q z) (Varying.positive q z) k x

def complete (m q r : Nat → Nat) : Records.Criteria m q r :=
  fun z k _ _ ↦ Every (Q := q z) (Varying.positive q z) k

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem collect (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (X : ∀ z, Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z))
    (lim : ∀ z a tags, Game.QueryBound (X z a tags) (q z+1)) :
    Records.loss S f X (complete m q r) =
    fun z k ↦ mean fun j ↦ diff (Groups.originalRate (Varying.positive q z) (S.K z)
      (S.e z) (f z) k (X z j) (S.S z) (fun _ ↦ invalid m q z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  funext z k
  refine congrArg mean (funext fun a ↦ ?_)
  exact Groups.sum_miss (Varying.positive q z) (S.K z) (S.e z) (f z) k (X z a)
    (S.S z) (Every (Q := q z) (Varying.positive q z) k) (lim z a)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
