module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysLength

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Scan (joins updates later added lastAdd)
open Wide.Select.Common.Pack

structure Match (a b : Observe.State U) : Prop where
  shadow : a.s = b.s
  add : joins a.log = joins b.log
  update : updates a.log = updates b.log

theorem Match.count {a b : Observe.State U} (eq : Match a b) (s : View) (x : U) (c : Nat) :
    rotations a.log s x c = rotations b.log s x c := by
  have same : added a.log s x = added b.log s x := by
    ext j
    simp only [added,Finset.mem_filter,eq.add]
  rw [rotations,rotations,lastAdd,lastAdd,same,later,later]
  congr 1
  ext j
  simp only [Finset.mem_filter,eq.update]

theorem Match.same_step {a b : Observe.State U} (eq : Match a b) (r : Request U) :
    Match (Observe.step a r).value (Observe.step b r).value := by
  have h := eq.add
  have t := eq.update
  unfold joins at h
  unfold updates at t
  refine ⟨?_,?_,?_⟩
  · simp only [Observe.step,eq.shadow]
  · simp only [Observe.step_log,joins,List.filterMap_append,eq.shadow,h]
  · simp only [Observe.step_log,updates,List.filterMap_append,eq.shadow,t]

theorem Match.advance {a b : Observe.State U} (eq : Match a b) (p : Rule U) (r : Request U) :
    Match (LateKeys.advance p a r) (Observe.step b r).value := by
  by_cases h : hidden p a r = true
  · cases r with
    | compromise x =>
      have hl := eq.add
      have ht := eq.update
      unfold joins at hl
      unfold updates at ht
      rw [LateKeys.advance,send,ite_eq_left h]
      change Match (Observe.step a (.create x [x])).value (Observe.step b (.compromise x)).value
      refine ⟨?_,?_,?_⟩
      · dsimp only [Observe.step]
        rw [eq.shadow]
        cases b.s <;> rfl
      · simp only [Observe.step_log,joins,List.filterMap_append,hl]
        rfl
      · simp only [Observe.step_log,updates,List.filterMap_append,ht]
        rfl
    | _ => contradiction
  rw [LateKeys.advance,send,ite_eq_right h]
  exact eq.same_step _

theorem unchanged_count (qs : List (Query U)) (x : U) (s : View) (c : Nat) :
    rotations (qs ++ [.compromise x s]) s x c = rotations qs s x c :=
  Stable.count (back := [.compromise x s]) (by
    intro e _ l mem
    obtain rfl := List.mem_singleton.mp mem
    exact fun eq ↦ nomatch eq) qs x c

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
