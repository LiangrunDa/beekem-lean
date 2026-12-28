module

public import Proofs.BeeKEM.Security.PhaseLearningClosurePlan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Labeling (Location)
open Pack.Keyed (Policy)
open HeldOut (Trace)

variable {P : Suite} {m q B W h t w k : Nat}

variable {α β : Type} (S : Labeling α m q B)

def Reason (a : α) : Location m q B → Prop
  | .initial i u => S.group a = i ∧ ∃ s, S.Demand (S.group a) s (S.view a s) ∧
      RosterInitial (S.trace a).dag (S.trace a).log s u
  | .row i s xs => S.group a = i ∧ S.view a s = xs ∧
      (Targets S.use (S.trace a).log s ∨ ∃ j, S.Demand (S.group a) j (S.view a j) ∧
        RosterRow (S.trace a).dag (S.trace a).log j s)

variable {S} {l : Location m q B} {f : β → α}

theorem marked_iff : S.Marked l ↔ ∃ a, Reason S a l := by
  cases l with
  | initial => rfl
  | row => exact Labeling.demand_iff ..

theorem previous {b : β} (reason : Reason S (f b) l) (miss : ¬(S.sample f).Marked l) :
    ∃ u : Location m q B, u.chain < l.chain ∧ S.Marked u ∧ ¬(S.sample f).Marked u := by
  cases l with
  | initial i x =>
    obtain ⟨eq,s,req,edge⟩ := reason
    refine ⟨.row (S.group (f b)) s (S.view (f b) s),?_,req,?_⟩
    · simp only [Location.chain]
      omega
    exact fun hit ↦ miss ⟨b,eq,s,hit,edge⟩
  | row i s xs =>
    obtain ⟨rfl,rfl,goal | ⟨j,req,edge⟩⟩ := reason
    · exact (miss (Labeling.Demand.target b s goal)).elim
    refine ⟨.row (S.group (f b)) j (S.view (f b) j),?_,req,?_⟩
    · simp only [Location.chain]
      have lt : s.val < j.val := edge.lt
      omega
    exact fun hit ↦ miss (Labeling.Demand.earlier b s j hit edge)

theorem exclusive {l : Location m q B} (must : S.Marked l) (miss : ¬(S.sample f).Marked l) :
    ∃ u : Location m q B, S.Marked u ∧ ∀ b, ¬Reason S (f b) u := by
  by_cases retained : ∃ b, Reason S (f b) l
  · obtain ⟨b,why⟩ := retained
    obtain ⟨u,lt,on,off⟩ := previous why miss
    exact exclusive on off
  exact ⟨l,must,not_exists.mp retained⟩
termination_by l.chain

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Closure
