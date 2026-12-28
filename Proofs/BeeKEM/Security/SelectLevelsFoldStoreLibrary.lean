module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreLabel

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

structure Library (m q : Nat → Nat) where
  size : Nat → Nat
  poly : PolyBound size
  entry : ∀ z, Fin (size z) → Storage.Table (m z) (q z)

namespace Library

variable (D : Library m q) (d : Target.Selectors m q)

def serves : PublicEvent m := fun z k t ↦
  ∃ j, Storage.Matches (D.entry z j) k (d z).2.2.1 t

def kept : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ D.serves d z k t

def missed : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ ¬ D.serves d z k t

theorem union (z k : Nat) : Screen.Accept (U := User (m z)) k (d z).2.2.1.val =
    fun t ↦ D.missed d z k t ∨ D.kept d z k t := by
  funext t
  apply propext
  simp only [missed,kept]
  tauto

theorem apart (z k t) (yes : D.kept d z k t) : ¬ D.missed d z k t :=
  fun bad ↦ bad.2 yes.2

variable (pm : PolyBound m) (pq : PolyBound q)

def groups : Grouping m q where
  size z := D.size z + 1
  poly := D.poly.add (PolyBound.const 1)
  part z k i t := (Storage.classify (D.entry z) k i t).value
  code z k := ⟨Storage.classify (D.entry z) k,fun _ _ ↦ rfl⟩
  time := ⟨_,(Storage.search_poly pm pq D.poly).add (PolyBound.const 3),
    fun z k _ i t len views ↦ Nat.add_le_add_right (Storage.search_steps (D.entry z) k i t len views) 3⟩

def split : Split d where
  G := D.groups pm pq
  accept := ⟨fun z k ↦ Storage.test (D.entry z) k (d z).2.2.1,_,Storage.test_poly_fee pm pq D.poly,
    fun z k _ t len views ↦ Storage.test_steps (D.entry z) k (d z).2.2.1 t len views⟩
  table z := Storage.code (D.entry z) (d z).2.2.1
  sound z k _ _ t log yes := Storage.sound (D.entry z) k (d z).2.2.1 t log yes

theorem selected : event (D.split d pm pq).accept = D.kept d := by
  funext z k t
  exact propext (Storage.tested _ _ _ t)

end Library

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
