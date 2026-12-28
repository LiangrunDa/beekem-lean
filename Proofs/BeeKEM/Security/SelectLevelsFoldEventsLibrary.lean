module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsLabel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

variable (D : Library m q) (d : Target.Selectors m q)

def serves : PublicEvent m := fun z k t ↦
  ∃ j, OperationTrace.Works (D.entry z j) (height (expanded m q) z) k (d z).2.2.1 t

def kept : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ serves D d z k t

def missed : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ ¬ serves D d z k t

theorem union (z k : Nat) : Screen.Accept (U := User (m z)) k (d z).2.2.1.val =
    fun t ↦ missed D d z k t ∨ kept D d z k t := by
  funext t
  apply propext
  simp only [missed,kept]
  tauto

theorem apart (z k t) (yes : kept D d z k t) : ¬ missed D d z k t := fun bad ↦ bad.2 yes.2

variable (pm : PolyBound m) (pq : PolyBound q)

def groups : Grouping m q where
  size z := D.size z + 1
  poly := D.poly.add (PolyBound.const 1)
  part z k i t := (OperationTrace.classify (D.entry z) (height (expanded m q) z) k i t).value
  code z k := ⟨OperationTrace.classify (D.entry z) (height (expanded m q) z) k,fun _ _ ↦ rfl⟩
  time := ⟨_,(OperationTrace.search_poly pm pq (poly_height (Forecast.poly pm pq)) D.poly).add
    (PolyBound.const 3),fun z k _ i t len views ↦
      Nat.add_le_add_right (OperationTrace.search_steps (D.entry z) _ k i t len views) 3⟩

def split : Split d where
  G := groups D pm pq
  accept := ⟨fun z k ↦ OperationTrace.test (D.entry z) (height (expanded m q) z) k (d z).2.2.1,
    _,OperationTrace.test_poly_fee pm pq (poly_height (Forecast.poly pm pq)) D.poly,
    fun z k _ t len views ↦ OperationTrace.test_steps (D.entry z) _ k (d z).2.2.1 t len views⟩
  table z := Storage.code (D.entry z) (d z).2.2.1
  sound z k _ _ t log yes := OperationTrace.sound (D.entry z) _ k (d z).2.2.1 t log yes

theorem selected : event (split D d pm pq).accept = kept D d := by
  funext z k t
  exact propext (OperationTrace.tested _ _ _ _ t)

theorem verified : Verified (split D d pm pq) :=
  fun z k _ _ t yes ↦ OperationTrace.safe (D.entry z) _ k (d z).2.2.1 t yes

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
