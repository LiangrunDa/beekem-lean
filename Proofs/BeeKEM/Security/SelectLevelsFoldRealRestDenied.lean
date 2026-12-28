module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestLimit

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

namespace CountTests

open Phase.Private.Window
open Folded
open OperationTrace (middle)
open Native
open Cuts (Full price)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {u : Many.Test m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open TracePlan (chosen required)

variable {i : Slot (q z)} {t : Transcript (User (m z))}

theorem denied_iff :
    denied m q z k i t ↔ ∃ M, (BoundedProfile.least (height q z) i t).value = some M ∧
      ∃ a, a ∈ chosen M ∧ a ∈ Exposure.revealed (q z) k t := by
  have eq {M : Profile (m z) (q z)}
      (found : (BoundedProfile.least (height q z) i t).value = some M) :
      ¬ Full (Varying.positive q z) k i t ↔
        ∃ a, a ∈ chosen M ∧ a ∈ Exposure.revealed (q z) k t := by
    obtain ⟨ready,rfl⟩ := AncestorCheck.recovered (Varying.positive q z) found
    rw [Full,TracePlan.full_iff (Varying.positive q z),and_iff_right ready,
      SharedRows.free_iff,Finset.not_disjoint_iff]
  constructor
  · rintro ⟨yes,no⟩
    obtain ⟨M,found⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨M,found,(eq found).mp no⟩
  rintro ⟨M,found,conflict⟩
  exact ⟨Option.isSome_iff_exists.mpr ⟨_,found⟩,(eq found).mpr conflict⟩

theorem denied_real (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k i.val t) :
    denied m q z k i t ↔ ¬ ∃ F, Covers F (Varying.positive q z) k i t := by
  rw [denied,and_iff_right (Native.present_of_hit run hit),exists_cover _ (run.ready hit)]
  rfl

theorem real (d : Target.Selectors m q) :
    RealIff q (overdue d) (fun z k t ↦
      Screen.Accept k (d z).2.2.1.val t ∧ denied m q z k (d z).2.2.1 t) := by
  intro z k pos _ t run
  rw [Threshold.overdue_iff d pos run]
  exact and_congr_right fun hit ↦ (and_iff_right (Native.present_of_hit run hit)).symm

theorem apart (yes : expensive m q L z k i t) : ¬ denied m q z k i t :=
  fun no ↦ no.2 yes.2.1

end CountTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
