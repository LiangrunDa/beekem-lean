module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareGoal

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

open Folded
open Cuts (Full)
open CountTests (denied)

namespace Wallet

variable {W : Law m} {u : Event m q}

def blocked (m q : Nat → Nat) : Event m q := fun z k x ↦
  Game.Accept k true x.2 ∧ ∃ i : Slot (q z), Screen.Marked i.val (record x.1.val x.2) ∧
    CountTests.denied m q z k i (record x.1.val x.2)

def conflict (m q : Nat → Nat) := anyAt (blocked m q)

def clear (u : Event m q) : Event m q := fun z k x ↦
  u z k x ∧ ¬ conflict m q z k x.2

theorem covered_iff {i : Slot (q z)} {t : Transcript (User (m z))}
    (yes : Native.present (height q z) i t) :
    (∃ F, Covers F (Varying.positive q z) k i t) ↔ Full (Varying.positive q z) k i t := by
  obtain ⟨M,found⟩ := Option.isSome_iff_exists.mp yes
  exact exists_cover _ (AncestorCheck.recovered (Varying.positive q z) found).1

theorem blocked_missed (B : Policies.Rules m q) (x : Point (m z) (q z))
    (bad : blocked m q z k x) : missedBy B z k x := by
  rcases x with ⟨p,t⟩
  obtain ⟨yes,i,mark,found,no⟩ := bad
  refine (missed_iff B p t).mpr ⟨yes,i,mark,found,?_⟩
  rintro ⟨a,ok⟩
  exact no ((covered_iff found).mp ⟨_,ok⟩)

theorem feasible (x : Point (m z) (q z)) (h : clear (eligible m q) z k x) :
    ∃ i : Slot (q z), Screen.Marked i.val (record x.1.val x.2) ∧
      ∃ F, Covers F (Varying.positive q z) k i (record x.1.val x.2) := by
  obtain ⟨⟨hit,i,mark,present⟩,none⟩ := h
  exact ⟨i,mark,(covered_iff present).mpr (Classical.byContradiction
    fun no ↦ none ⟨x.1,hit,i,mark,present,no⟩)⟩

theorem split (B : Policies.Rules m q) (z k : Nat) : anyAt (missedBy B) z k =
    fun t ↦ conflict m q z k t ∨ anyAt (clear (missedBy B)) z k t := by
  funext t
  apply propext
  constructor
  · rintro ⟨p,no⟩
    exact or_iff_not_imp_left.mpr fun h ↦ ⟨p,no,h⟩
  rintro (⟨p,bad⟩|⟨p,no,_⟩)
  · exact ⟨p,blocked_missed B _ bad⟩
  exact ⟨p,no⟩

theorem apart (z k : Nat) (t : Transcript (User (m z))) (yes : anyAt (clear u) z k t) :
    ¬ conflict m q z k t := by
  obtain ⟨_,_,no⟩ := yes
  exact no

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
