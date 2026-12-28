module

public import Proofs.BeeKEM.PPT.Frontier.InspectPass
public import Proofs.BeeKEM.PPT.Frontier.ClientGame
public import Proofs.BeeKEM.PPT.Frontier.Channel
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (input step)
open IdealSecret (Bits)

section Local

variable {D : Suite} {d h n : Nat} {st : Option (Public.Group (User M) D)}
    {group : Public.Group (User M) D}

def Within (d : Nat) (st : Option (Public.Group (User M) D)) : Prop :=
  ∀ group, st = some group → group.rank ≤ d+1 ∧ ∀ i, group.rank ≤ i → group.net.dag.past i = ∅

theorem Within.empty : Within d (none : Option (Public.Group (User M) D)) :=
  fun _ eq ↦ nomatch eq

theorem Within.mono (ok : Within d st) : Within (d+1) st :=
  fun grp eq ↦ ⟨(ok grp eq).1.trans (Nat.le_succ _), (ok grp eq).2⟩

theorem Within.create (u : User M) (pk : D.PK) : Within d (some (Public.Group.create u pk)) := by
  intro _ eq; cases Option.some.inj eq
  exact ⟨Nat.succ_le_succ (Nat.zero_le _),fun _ _ ↦ rfl⟩

theorem Within.publish (ok : Within d (some group)) (u : User M) (msg : Message (User M) D) :
    Within (d+1) (some (group.publish u msg)) := by
  intro _ eq; cases Option.some.inj eq
  have rank : (group.publish u msg).rank = group.rank + 1 := nextId_insert group.seen
  rw [rank]
  refine ⟨Nat.succ_le_succ (ok group rfl).1,fun i hi ↦ ?_⟩
  have no : i ∉ group.seen := fun mem ↦ (lt_nextId mem).not_ge (Nat.le_of_succ_le hi)
  change parents group.net.dag group.seen (group.inbox u) i = ∅
  change nextId group.seen < i at hi
  rw [parents, ite_eq_right (Nat.ne_of_gt hi), ite_eq_right no]

theorem Within.deliver (ok : Within d (some group)) (u : User M) (c : Nat) (x : User M) :
    Within (d+1) (group.deliver u c x).state := by
  unfold Public.Group.deliver
  split
  · exact ok.mono
  · split
    · split
      · intro _ eq; cases Option.some.inj eq
        exact ok.mono group rfl
      · exact ok.mono
    · exact ok.mono

theorem Within.process (ok : Within d st) (I : Public.Inputs (User M) D) (k : Nat)
    (req : Request (User M)) :
    Within (d+1) (I.process k st req).state := by
  cases st with
  | none =>
    cases req with
    | create u xs =>
      cases xs
      · exact .create u (I.initial u)
      · exact .empty
    | _ => exact .empty
  | some grp =>
    cases req with
    | add u x =>
      rw [Public.Inputs.process]
      split
      · exact ok.publish u (.add x (I.initial x))
      · exact ok.mono
    | remove u x =>
      rw [Public.Inputs.process]
      split
      · exact ok.publish u (.remove x ((grp.tree u).direct x))
      · exact ok.mono
    | update u =>
      rw [Public.Inputs.process]
      split
      · exact ok.publish u (.update u (I.patch u grp.rank (grp.tree u)) ((grp.tree u).direct u))
      · exact ok.mono
    | deliver u c x => exact ok.deliver u c x
    | create _ xs => cases xs <;> exact ok.mono
    | _ => exact ok.mono

theorem Within.plain {s : Public.State (User M) D} (ok : Within d s.1)
    (I : Public.Inputs (User M) D) (k : Nat) (req : Request (User M)) :
    Within (d+1) (I.plain k s req).state.1 := by
  cases req with
  | challenge | reveal => exact ok.mono
  | _ => exact ok.process I k _

theorem Within.call {s : Public.State (User M) D} (ok : Within d s.1)
    (R : Mask M Q) (hh : 0 < h) (fill : D.SK) (bk : Select.Book D)
    (C : Wide.Meter.Cache D M Q h) (limit : Nat) (t : Nat → Bits n)
    (value : Public.Root (User M) D → Bits n) (k : Nat) (req : Request (User M)) :
    Within (d+1)
      (hostCall (Guarded.session R hh fill bk C limit t value) k s req).state.1 := by
  simp only [hostCall, Guarded.session, Select.Meter.step_value R fill bk C hh k limit t value]
  exact ok.plain _ _ _

theorem Within.bound {s : Public.State (User M) D} (ok : Within d s.1) (le : d ≤ Q+1) :
    DagBound Q (Public.graph s) := by
  intro i hi
  cases h : s.1 with
  | none => simp only [Public.graph,h]; rfl
  | some grp =>
    obtain ⟨b,old⟩ := ok grp h
    rw [Public.graph,h]
    exact old i (by omega)

end Local

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits}
    {t : Ticket m q r L} {f : MapKey (P t.z) (bits t.z)}
    {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)}
    {st : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}

theorem reached_within (h : t.reached S f v R st i log win) : Within log.length st.1 := by
  unfold Ticket.reached at h
  induction h with
  | start => exact .empty
  | after _ req ih =>
    rw [List.length_append, List.length_singleton]
    unfold Ticket.trialGame Guarded.game
    exact ih.call _ _ _ _ _ _ _ _ _ req

theorem reached_bound (h : t.reached S f v R st i log win) (le : log.length ≤ q t.z + 1) :
    DagBound (q t.z) (Public.graph st) :=
  (reached_within h).bound le

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
