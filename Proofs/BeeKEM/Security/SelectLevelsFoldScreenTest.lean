module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenReject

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin stage)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

structure Enforces (d : Target.Selectors m q) (e : PublicEvent m) (u : Spot.Test m q) : Prop where
  guesses : ∀ z k t, Timing.Actual t.dag t.log →
    ((t.guess = true ∧ (u.run z k t).value = true) ↔ e z k t)
  accepts : ∀ z k t, Timing.Actual t.dag t.log → e z k t → Screen.Accept k (d z).2.2.1.val t

def screen (D : Library m q) (d : Target.Selectors m q) (pm : PolyBound m)
    (pq : PolyBound q) : Spot.Test m q :=
  ⟨fun z k ↦ Storage.reject (D.entry z) k (d z).2.2.1,_,
    (Storage.test_poly_fee pm pq D.poly).add (PolyBound.const 1),
    fun z k _ t len views ↦ Storage.reject_steps (D.entry z) k (d z).2.2.1 t len views⟩

theorem enforce (pm : PolyBound m) (pq : PolyBound q) (ok : Remainder d e) :
    ∃ u : Spot.Test m q, Enforces d e u := by
  obtain ⟨D,same⟩ := ok
  exact ⟨screen D d pm pq,fun z k t log ↦
    (Storage.reject_iff (D.entry z) k (d z).2.2.1 t).trans (same z k t log),
    fun z k t log yes ↦ ((same z k t log).mpr yes).1⟩

theorem Enforces.eq (ok : Enforces d e u) : ActualEq (event u) e := by
  intro z k t log
  constructor
  · exact fun yes ↦ (ok.guesses z k t log).mp ⟨yes.1.2,yes.2⟩
  exact fun yes ↦ ⟨(ok.accepts z k t log yes).1,((ok.guesses z k t log).mpr yes).2⟩

theorem Enforces.kept (ok : Enforces d e u) (s : Schedule q)
    (t : Transcript (User (m z))) (log : Timing.Actual t.dag t.log)
    (visible : Public.visible t = t) (yes : (EndFilter.accept (u.run z (s.win z)) t).guess = true) :
    e z (s.win z) (EndFilter.accept (u.run z (s.win z)) t) := by
  obtain ⟨same,pass⟩ := EndFilter.kept _ _ yes
  rw [same]
  rw [visible] at pass
  exact (ok.guesses _ _ _ log).mp ⟨same ▸ yes,pass⟩

def Spread (s : Schedule q) (d : Target.Selectors m q) (b : Nat) (W : Law m) :=
  ∀ z, Thin W d b z (s.win z) (fun t ↦ t.guess = true)

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
