module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

namespace Intervals
open Timing
open Frontier (users)
open Bands.Mirror (minimum)
open Oracle.RandomBits (SameTraining)
open Learning.Joint (outputs)
open Phase.Auto (Cuts)

open Bands.Mirror hiding rank
open Neighborhood (Sub)
variable {m q k lo hi r : Nat} {v t : Transcript (User m)}
    {qs ys : List (Query (User m))} {i : Wide.Slot q} {X Y : Mask m q}

namespace Breaks

variable {g : DAG} {x y : User m} {z : Roster.Tags (User m)} {d e : Nat}
    {ids : List Nat} {s : View}

def Stayed (qs : List (Query (User m))) (s : View) (x : User m) : Prop :=
  ∀ i ∈ s, ∀ a, Query.remove a x i ∉ qs

namespace Presence

open Roster

theorem one (safe : ∀ a, eventAt qs e ≠ some (.remove a x)) :
    push qs z e x ≠ none ↔ z x ≠ none ∨ ∃ a, eventAt qs e = some (.add a x) := by
  rw [push]
  cases ev : eventAt qs e with
  | none => simp
  | some r =>
    cases r with
    | add a u =>
      by_cases same : x = u
      · subst u
        cases h : z x <;> simp [h]
      simp [same,Ne.symm same]
    | remove a u =>
      have off : x ≠ u := by
        intro eq
        subst u
        exact safe a (by assumption)
      simp [off]
    | update u =>
      by_cases same : x = u
      · subst u
        cases h : z x <;> simp [h]
      simp [same]

theorem walk (safe : ∀ e ∈ ids, ∀ a, eventAt qs e ≠ some (.remove a x)) :
    pass qs z ids x ≠ none ↔ z x ≠ none ∨ ∃ e ∈ ids, ∃ a, eventAt qs e = some (.add a x) := by
  induction ids generalizing z with
  | nil => simp [Roster.pass]
  | cons i ids ih =>
    change pass qs (push qs z i) ids x ≠ none ↔ _
    rw [ih (fun e h ↦ safe e (List.mem_cons_of_mem _ h)),one (safe i List.mem_cons_self)]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,or_assoc]

theorem group (safe : ∀ e ∈ ids, ∀ a, eventAt qs e ≠ some (.remove a x)) :
    batch qs z ids x ≠ none ↔ z x ≠ none ∨ ∃ e ∈ ids, ∃ a, eventAt qs e = some (.add a x) := by
  have keep : ¬ deleted qs ids x = true := by
    intro bad
    obtain ⟨e,mem,hit⟩ := List.any_eq_true.mp bad
    split at hit
    · rename_i a b eq
      rw [decide_eq_true_eq] at hit
      subst b
      exact safe e mem a eq
    contradiction
  simpa only [batch,ite_eq_right keep] using walk (z := z) safe

theorem replay_live (safe : ∀ e ∈ s, ∀ a, eventAt qs e ≠ some (.remove a x)) :
    Roster.replay g qs d s x ≠ none ↔
      Roster.creator g qs d = some x ∨ ∃ e ∈ s, ∃ a, eventAt qs e = some (.add a x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [Roster.replay]
    split
    · rename_i ne
      have lt := g.prior_lt ne
      have hs : ∀ e ∈ (g.batch s).sort, ∀ a, eventAt qs e ≠ some (.remove a x) :=
        fun e h ↦ safe e (g.batch_sub _ ((Finset.mem_sort _).mp h))
      rw [group hs,ih _ lt (fun e h ↦ safe e (lt.1 h))]
      simp only [Finset.mem_sort,or_assoc]
      have eq (i : Nat) : i ∈ g.prior s ∨ i ∈ g.batch s ↔ i ∈ s := by
        rw [← Finset.mem_union,g.partition]
      simp only [← eq,or_and_right,exists_or]
    · rename_i empty
      rw [Finset.not_nonempty_iff_eq_empty.mp empty]
      unfold Roster.start
      split <;> simp_all

theorem remove_event (h : eventAt qs e = some (.remove y x)) : Query.remove y x e ∈ qs := by
  rw [eventAt] at h
  cases found : (Roster.events qs).find? (fun a ↦ decide (a.1 = e)) <;> rw [found] at h
  · contradiction
  rename_i r
  obtain ⟨i,b⟩ := r
  obtain rfl := Option.some.inj h
  have yes := List.find?_some found
  have same : i = e := of_decide_eq_true (show decide (i = e) = true from yes)
  subst i
  obtain ⟨call,hit,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  cases call <;> simp [Roster.item] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact hit

theorem monotone {c : Nat} (sub : g.past d ⊆ g.past c)
    (agree : Roster.creator g qs d = Roster.creator g qs c)
    (safe : Stayed qs (g.past c) x) (live : Roster.active g qs d x = true) :
    Roster.active g qs c x = true := by
  have clear : ∀ e ∈ g.past c, ∀ a, eventAt qs e ≠ some (.remove a x) :=
    fun e he a h ↦ safe e he a (remove_event h)
  rw [active,Option.isSome_iff_ne_none,stamp,replay_live clear]
  rw [active,Option.isSome_iff_ne_none,stamp,replay_live (fun e he ↦ clear e (sub he)),agree] at live
  exact live.imp_right fun ⟨e,he,h⟩ ↦ ⟨e,sub he,h⟩

theorem author {P : Suite} {v : BeeKEM.Sample (User m) P} {c : Nat}
    (log : Roster.Aligned v g qs) (member : c ∈ v.seen) (past : d ∈ g.past c)
    (pos : 0 < d) (up : Query.update x d ∈ qs) (safe : Stayed qs (g.past c) x) :
    Roster.active g qs c x = true := by
  obtain ⟨mem,τ,sent⟩ := update_of_log log pos up
  refine monotone (g.past_closed c _ past)
    ((log.creator mem).trans (log.creator member).symm) safe ?_
  rw [log.active_iff mem]
  have ok := (v.honest d mem).1
  rw [sent] at ok
  exact ok

structure Recorded (t : Transcript (User m)) : Prop extends Truth t where
  active : ∀ c, 0 < c → IsUpdate t.log c → ∀ d ∈ t.dag.past c, ∀ x,
    Query.update x d ∈ t.log → Stayed t.log (t.dag.past c) x →
      Roster.active t.dag t.log c x = true

theorem recorded {Ω : Type} {P : Suite} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (A : Phase.Player (User m) P n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) :
    Recorded (Public.visible ((D.derived f).game.run A k w ω)) := by
  have valid := Truth.derived D f A k w ω
  have log := Roster.aligned_derived D k ω w A f
  refine ⟨valid,?_⟩
  intro c pos up d prior x rot safe
  exact author log (Learning.Ground.present log pos up) prior (valid.log.past _ pos up d prior) rot safe

end Presence

end Breaks

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
