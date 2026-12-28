module

public import Proofs.BeeKEM.PPT.Frontier.PathProjection

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Levels.Family
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute
open Select.Meter (Actor)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped clipped_pos)
open HistoryClient

namespace Paths

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {T : Tagged P bits m q σ r}
    {D : Phase.Private.Original P bits m σ r} {z : Nat}

open Training

variable {flex : Bool} {X Y : Players P bits m q r}

noncomputable def changeLog {M : Nat} (remove : Bool) (t : Transcript (User M)) :=
  if remove then VisibleRoute.project t else t

def Rosters (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (remove : Bool) : Prop :=
  ∃ d : Nat, ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i : Wide.Slot (q z),
    ∃ R : Finset (Finset (Neighborhood.Coord (m z) (q z))), R.card ≤ (z+1)^d ∧
      ∀ l ω, let t := idealLog S flex X z k l ω
        Screen.Accept k i.val t → TracePlan.roster i t ∈ R ∧ TracePlan.LocalPeers i t ∧
          ¬ Levels.Frontier.laterInvite t ∧ (remove = false → ¬ TracePlan.Unseen i t)

def Catalog (S : Setup P bits) (flex : Bool) (Y : Players P bits m q r) : Prop :=
  ∃ d : Nat, ∀ᶠ z in Filter.atTop, ∀ k, 1 ≤ k → k ≤ q z+2 → ∀ i : Wide.Slot (q z),
    ∃ R : Finset (Finset (Neighborhood.Coord (m z) (q z))), R.card ≤ (z+1)^d ∧
      ∀ a u bit j, let t := Training.actual S flex Y z k a u bit j
        Screen.Accept k i.val t → TracePlan.chosen (TracePlan.required (Varying.positive q z) i t) ∈ R ∧
          Online.Cuts.Full (Varying.positive q z) k i t

theorem ideal_real (lim : Bounded X) {k : Nat}
    {l : Fin (Phase.Private.count r z)}
    {ω : Coins (Draw (P z) (m z) (q z) (Varying.height q z)) (Bits (bits z))} :
    Replay.RealLog (q z) (Varying.positive q z) k (idealLog S flex X z k l ω) :=
  Replay.Script.derived (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (Varying.height q z) (Varying.positive q z) (S.K z) (S.e z))
    (mode S flex m q z) k ω (fun _ ↦ false) _ (lim z k l _)

private theorem catalog_entry {M Q H k : Nat} {hh : 0 < H} {i : Wide.Slot Q}
    {s t : Transcript (User M)} {R : Finset (Finset (Neighborhood.Coord M Q))} {remove : Bool}
    (run : Replay.RealLog Q hh k s) (live : Replay.RealLog Q hh k t)
    (eq : t = changeLog remove s) (lo : 1 ≤ k)
    (rule : Screen.Accept k i.val s → TracePlan.roster i s ∈ R ∧ TracePlan.LocalPeers i s ∧
      ¬ Levels.Frontier.laterInvite s ∧ (remove = false → ¬ TracePlan.Unseen i s))
    (hit : Screen.Accept k i.val t) :
    TracePlan.chosen (TracePlan.required hh i t) ∈ R ∧ Online.Cuts.Full hh k i t := by
  have hs : Screen.Accept k i.val s := by
    subst t
    cases remove
    · exact hit
    exact (VisibleRoute.screen s i.val).mp hit
  obtain ⟨mem,peers,once,clear⟩ := rule hs
  have same : TracePlan.required hh i t = TracePlan.required hh i s := by
    subst t
    cases remove
    · rfl
    exact (VisibleRoute.same s).required hh i
  refine ⟨by rw [same,run.local_roster hs.2.2 peers]; exact mem,?_⟩
  have ok : TracePlan.LocalPeers i t ∧ ¬ Levels.Frontier.laterInvite t ∧ ¬ TracePlan.Unseen i t := by
    subst t
    cases remove
    · exact ⟨peers,once,clear rfl⟩
    exact ⟨(project_peers s i).mpr peers,fun bad ↦ once ((project_invite s).mp bad),
      (VisibleRoute.visible s).not_unseen i⟩
  by_contra bad
  rcases Levels.Frontier.timing_of_denied live hit lo bad ok.2.2 with ⟨_,no⟩|⟨back,_⟩
  · exact no ok.1
  exact ok.2.1 back

theorem Rosters.catalog {remove : Bool} (ok : Rosters S flex X remove)
    (lim : Bounded X) (live : Bounded Y) (src : Origin S flex X Y (fun _ ↦ changeLog remove)) :
    Catalog S flex Y := by
  obtain ⟨d,ev⟩ := ok
  refine ⟨d,?_⟩
  filter_upwards [ev,src] with z rules get
  intro k lo hi i
  obtain ⟨R,small,rule⟩ := rules k lo hi i
  refine ⟨R,small,?_⟩
  intro a u bit j t hit
  obtain ⟨l,ω,eq⟩ := get k lo hi a u bit j
  exact catalog_entry (ideal_real lim) (real_log live) eq lo (rule l ω) hit

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
