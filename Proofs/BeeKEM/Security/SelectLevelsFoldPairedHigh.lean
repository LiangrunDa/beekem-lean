module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedJoin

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
open Cuts (Full price)
open Separator

namespace Paid

variable {W : Law m} {u : Event m q}

variable (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
    {t : Transcript (User (m z))} {p : Slot (q z)}

theorem high (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (yes : Wallet.clear (missedBy (menu pm pq pL)) z k (p,t)) :
    ∃ i : Slot (q z), Screen.Marked i.val (record p.val t) ∧ Screen.Accept k i.val t ∧
      CountTests.expensive m q L z k i t := by
  obtain ⟨miss,no⟩ := yes
  obtain ⟨accepted,i,mark,present,absent⟩ := (missed_iff _ p t).mp miss
  have sim := Survives.Position.follows p.val t
  have all : Screen.Accept k i.val t := ⟨accepted,sim.asked _ mark⟩
  have full : Full (Varying.positive q z) k i t := by
    apply (Native.Pricing.full _ sim).mpr
    exact Classical.byContradiction fun bad ↦ no ⟨p,accepted,i,mark,present,bad⟩
  refine ⟨i,mark,all,Native.present_of_hit run all,full,
    (Cuts.total_le run all full).trans (Density.touched_bound run all),?_⟩
  apply lt_of_not_ge
  intro low
  obtain ⟨a,ok⟩ := hit pm pq pL run all full low (record p.val t)
  have same : OperationTrace.Same t (record p.val t) := ⟨rfl,Phase.events sim.edits⟩
  apply absent
  refine ⟨a,?_⟩
  rwa [Covers,← same.required (Varying.positive q z),← Phase.outsideWallet_iff sim.edits]

def costly (m q L : Nat → Nat) : PublicEvent m :=
  fun z k t ↦ Many.someSlot (CountTests.expensive m q L) z k t ∧ ¬ Wallet.conflict m q z k t

theorem sub : RealSub q (anyAt (Wallet.clear (missedBy (menu pm pq pL)))) (costly m q L) := by
  rintro z k _ _ t run ⟨p,yes⟩
  obtain ⟨i,_,ok,large⟩ := high pm pq pL run yes
  exact ⟨⟨i,ok,large⟩,yes.2⟩

end Paid

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
