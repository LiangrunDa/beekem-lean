module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenWindows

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
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

def scored (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ Screen.Accept k (d z).2.2.1.val t

def blank (m q : Nat → Nat) : Library m q :=
  ⟨fun _ ↦ 0,PolyBound.const 0,fun _ j ↦ j.elim0⟩

theorem keep (pm : PolyBound m) (pq : PolyBound q) (d : Target.Selectors m q) :
    Enforces d (scored d) (screen (blank m q) d pm pq) := by
  constructor
  · intro z k t _
    rw [screen,Storage.reject_iff]
    exact ⟨And.left,fun h ↦ ⟨h,fun ⟨i,_⟩ ↦ i.elim0⟩⟩
  exact fun _ _ _ _ h ↦ h

variable {p : Flags m} {j : Tokens m q} {t : Transcript (User (m z))}

theorem wrapped (F : EndFilter.Test (User (m z))) (mark : Marked p d j z t) :
    Marked p d j z (EndFilter.accept F t) := by
  intro yes
  have eq := (EndFilter.kept F t yes.2).1
  rw [eq] at yes ⊢
  exact mark yes

variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (pq : PolyBound q) (u : Spot.Test m q)

theorem flex_wrapped {c : TaggedRun P bits m q} (mark : FlexMarked hh S c j) :
    FlexMarked hh S (c.restrict pq u) j := by
  intro z bit ω
  simp only [TaggedRun.restrict,selectFlex,FinalTests.flex_player,EndFilter.run_filter]
  exact wrapped _ (mark z bit ω)

theorem raw_wrapped {c : PlainRun P bits m q} (mark : RawMarked hh S c j) :
    RawMarked hh S (c.restrict pq u) j := by
  intro z bit ω
  simp only [PlainRun.restrict,selectRaw,FinalTests.raw_player,EndFilter.run_filter]
  exact wrapped _ (mark z bit ω)

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
