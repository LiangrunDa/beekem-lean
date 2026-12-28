module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeClose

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

def gate (D : Condition m q) (pq : PolyBound q) : Spot.Test m q where
  run z k t :=
    let x := Cost.check t.dag k t.log
    let y := D.test.run z k t
    ⟨x.value && !y.value,x.steps + y.steps + 3⟩
  cheap := by
    obtain ⟨p,pp,fee⟩ := D.test.cheap
    have check := Cost.check_poly (pq.add (PolyBound.const 1)) (pq.add (PolyBound.const 1))
    exact ⟨_,(check.add pp).add (PolyBound.const 3),fun z k pos t len views ↦
      Nat.add_le_add_right (Nat.add_le_add (Cost.check_steps len views) (fee z k pos t len views)) 3⟩

variable (D : Condition m q) (pq : PolyBound q)

theorem gate_eq (z k : Nat) (t : Transcript (User (m z))) :
    t.guess = true ∧ ((gate D pq).run z k t).value = true ↔ excluded D z k t := by
  simp only [gate,excluded,Bool.and_eq_true,Cost.check_iff,Bool.not_eq_true',← Bool.not_eq_true,
    D.eval,Game.Accept]
  tauto

theorem scored (z k : Nat) :
    EndFilter.scored ((gate D pq).run z k) k = excluded D z k := by
  funext t
  apply propext
  rw [← gate_eq D pq]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦ ⟨((gate_eq D pq _ _ _).mp h).1,h.2⟩⟩

theorem endpoint {U : Suite} {n l : Nat} (s : Schedule q)
    (G : Data (User (m z)) (Draw U (m z) (q z) l) U n)
    (f : Transform (Draw U (m z) (q z) l) n)
    (B : Draw U (m z) (q z) l → Player U n (m z))
    (bit : Bool) (ω : Coins (Draw U (m z) (q z) l) (Bits n)) :
    let t := Endpoint.run G f (fun x ↦ EndFilter.wrap ((gate D pq).run z (s.win z)) (B x))
      (s.win z) bit ω
    t.guess = true → excluded D z (s.win z) t := by
  rw [EndFilter.run_filter]
  intro t yes
  obtain ⟨eq,pass⟩ := EndFilter.kept _ _ yes
  rw [show t = _ from eq]
  exact (gate_eq D pq _ _ _).mp ⟨eq ▸ yes,pass⟩

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
