module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRangeAll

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

open Cutoff.Forcing.Personal (trials)
open Storage.Personal (Expensive)

def costly (D : Library m q) (b : Nat) (L : Nat → Nat) : Test m q :=
  fun z k i t ↦ Expensive (D.entry z) b (L z) k i t

theorem costly_covers (D : Library m q) (pm : PolyBound m) (pq : PolyBound q)
    (pL : PolyBound L) (b : Nat) :
    Covers (collect (trials D pm) pm pq pL b) (costly D b L) := by
  apply collect_covers
  intro z k _ t log i hit no
  rw [costly,Expensive] at no
  push Not at no
  obtain ⟨a,c,s,H,few,apart,cheap⟩ := no
  exact Storage.Personal.frequent log hit apart few cheap

def high (m q : Nat → Nat) (b : Nat) : Test m q :=
  fun z k i t ↦ Expensive (Storage.stock (m z) (q z) (z^b)) b (z^b) k i t

noncomputable def book (pm : PolyBound m) (pq : PolyBound q) (b : Nat) : Library m q :=
  collect (trials (Library.masks m pq (Limit.power b)) pm) pm pq (Limit.power b) b

theorem book_covers (pm : PolyBound m) (pq : PolyBound q) (b : Nat) :
    Covers (book pm pq b) (high m q b) :=
  costly_covers (Library.masks m pq (Limit.power b)) pm pq (Limit.power b) b

theorem high_price (hit : high m q b z k i t) (s : Finset (User (m z))) (few : s.card ≤ b) :
    z^b < Storage.Personal.price s k i t := Storage.Personal.Expensive.price_lt hit few

theorem high_bits (hit : high m q b z k i t) (pos : 0 < z)
    (s : Finset (User (m z))) (few : s.card ≤ b) :
    Nat.log 2 z * b < Storage.Personal.bits s k i t :=
  Storage.Personal.bit_lower pos (high_price hit s few)

def long (m q : Nat → Nat) (b : Nat) : Test m q :=
  fun z k i t ↦ 0 < z → ∀ s : Finset (User (m z)), s.card ≤ b →
    Nat.log 2 z * b < Storage.Personal.bits s k i t

theorem long_covers (pm : PolyBound m) (pq : PolyBound q) (b : Nat) :
    Covers (book pm pq b) (long m q b) :=
  fun _ _ cap _ log _ hit no ↦ book_covers pm pq b cap log hit fun large ↦ no (high_bits large)

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
