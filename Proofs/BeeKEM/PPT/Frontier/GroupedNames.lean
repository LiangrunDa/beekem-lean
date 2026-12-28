module

public import Proofs.BeeKEM.PPT.Frontier.GroupedTotal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Grouped

variable {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q} {t : Transcript (User M)}
open TracePlan (roster chosen required)
open Exposure (wallet)
open ScreenLog (masked)
open Neighborhood (Coord)
open Finset Classical

theorem asks (lo : 0 < k) (I : Finset Nat) (d : Nat) (l : List (Query (User M)))
    (x : User M) (s : View) :
    Query.compromise x s ∈ ScreenLog.project (mask user k I) d l ↔
      x.val ∈ I ∧ Query.compromise x s ∈ l := by
  induction l generalizing d with
  | nil => simp [ScreenLog.project]
  | cons r l ih =>
    have eq : Query.compromise x s = ScreenLog.send (mask user k I) d r ↔
        x.val ∈ I ∧ Query.compromise x s = r := by
      cases r <;> simp [ScreenLog.send,mask,user]
      rename_i a v
      by_cases keep : a.val ∈ I <;> simp [keep,lo.ne'] <;> grind
    rw [ScreenLog.project,List.mem_cons,eq,ih,List.mem_cons,and_or_left]

theorem wallet_eq {u : Transcript (User M)} (eq : OperationTrace.Same u t)
    (x : User M) (s : View) : wallet Q k u x s = wallet Q k t x s := by
  have events : Scan.personalEvents u.log s x = Scan.personalEvents t.log s x := by
    ext a
    simp only [Scan.mem_personalEvents,← Roster.add_log,eq.log,eq.update]
  have added : Scan.added u.log s x = Scan.added t.log s x := by
    ext a
    simp only [Scan.mem_added,← Roster.add_log,eq.log]
  ext a
  cases a with
  | inl =>
    rw [Exposure.initial_mem,Exposure.initial_mem,← Scan.after_adds,← Scan.after_adds]
    simp only [Scan.issuedAfter,events,Scan.lastAdd,added]
    rfl
  | inr =>
    simp only [Exposure.row_mem,eq.update,Scan.issuedAfter,events]

def Conflict (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M)) (n : Nat) :=
  ∃ x : User M, x.val = n ∧ ∃ s, Query.compromise x s ∈ t.log ∧
    ∃ a ∈ chosen (required hh i t), a ∈ wallet Q k t x s

theorem by_name (lo : 1 ≤ k) (ready : TracePlan.Feasible h i t) (n : Nat) :
    Cuts.Full hh k i (masked (mask user k {n}) t) ↔ ¬ Conflict hh k i t n := by
  have eq := same user k t {n}
  rw [Cuts.Full, TracePlan.full_iff hh, eq.feasible, and_iff_right ready, eq.required,
    SharedRows.free_iff, disjoint_left]
  constructor
  · rintro free ⟨x,rfl,s,leak,a,need,held⟩
    apply free need
    rw [Exposure.mem_revealed]
    exact ⟨x,s,(asks lo _ _ _ x s).mpr ⟨mem_singleton_self _,leak⟩,by rwa [wallet_eq eq]⟩
  intro none a need shown
  obtain ⟨x,s,leak,held⟩ := Exposure.mem_revealed.mp shown
  obtain ⟨whereAt,ask⟩ := (asks lo _ _ _ x s).mp leak
  exact none ⟨x,mem_singleton.mp whereAt,s,ask,a,need,by rwa [← wallet_eq eq]⟩

end Grouped

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
