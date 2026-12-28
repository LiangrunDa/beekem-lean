module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherPath

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide Wide.Select Wide.Select.Timing
open Phase.Learning (Ground Replayed)
open Phase.Learning.HeldOut (Trace)
open Phase.Traffic.ScanRows.Intervals.Breaks (Truth)
open Phase.Private.Window

variable {a x : User m} {xs : List (User m)} {s : View} {t u : Trace m}

open Phase.Learning
open Phase.Learning.BatchFit.Prune.Filtered
open Wide.Select.Common.Pack

variable {L : Nat} {C : Fin L → Roster m} {c : Fin L} {A : Wide.Player P n m}

def table (C : Fin L → Roster m) (q : Nat) : Script.Table m q L :=
  Script.table fun c i ↦
    let a := (C c).founder
    let xs := (C c).guests
    if i.val+1 = lastIndex xs then some (Script.Catalog.clip i (startLog a xs)) else none

theorem small (C : Fin L → Roster m) (q : Nat) : (table C q).Small := by
  intro c i hist eq
  simp only [table,Script.table_at] at eq
  split at eq
  · obtain rfl := Option.some.inj eq
    exact ⟨(List.length_filter_le _ _).trans (List.length_take_le ..),Script.key_twice _⟩
  contradiction

theorem Canonical.fit (ok : Canonical (C c).founder (C c).guests q k u)
    (bound : u.log.length ≤ q+1) :
    (table C q).Matches c u := by
  have active : (table C q).active c = fun i ↦ i ∈ maxima q u := by
    funext i
    apply propext
    simp only [Script.Table.active,table,Script.table_at,ok.single,Finset.mem_singleton]
    split
    · rename_i hit
      exact iff_of_true rfl (Fin.ext (Nat.succ.inj (hit.trans (index_eq ok.room).symm)))
    rename_i miss
    exact iff_of_false Bool.false_ne_true (fun he ↦ miss (he ▸ index_eq ok.room))
  refine ⟨?_,?_⟩
  · rw [active]
    exact maxima_roots q u
  rw [active]
  intro i hit
  have atIndex : i.val+1 = lastIndex (C c).guests := by
    rw [ok.single,Finset.mem_singleton] at hit
    exact hit ▸ index_eq ok.room
  have len : (Journal.word i u).length ≤ q+1 :=
    (List.length_filter_le _ _).trans ((through_length i u.log).trans bound)
  simp only [table,Script.table_at,ite_eq_left atIndex,Script.Catalog.clip,← ok.word hit,
    List.take_of_length_le len]
  exact congrArg some (Script.key_twice _)

theorem Canonical.demand (ok : Canonical (C c).founder (C c).guests q k u)
    (bound : u.log.length ≤ q+1) :
    (table C q).demand c = Common.least q (Common.all m) u :=
  (ok.fit bound).eq ok.replayed

theorem Follows.matching (ok : Follows C A)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) (bound : Game.QueryBound A (q+1)) (window : Nat) :
    let t := Last.front window (Public.visible ((D.derived f).game.run A k w ω))
    (∃ c, (table C q).Matches c t) ∧ Common.clear q (Common.all m) window t = true := by
  obtain ⟨c,built⟩ := ok.front D f k w ω bound window
  exact ⟨⟨c,built.fit ((latest_pre ..).length_le.trans (bound.length _ _ _ _))⟩,built.clear⟩

theorem panel {K N : Nat} (pos : 0 < L) (Y : Fin N → Trace m)
    (bound : ∀ i, (Y i).log.length ≤ q+1)
    (reach : ∀ i, ∃ c, Canonical (C c).founder (C c).guests q K (Y i)) :
    VCD.Input.Training.Panel.pass q K L Y = true := by
  have covers : (table C q).Includes (Set.range Y) := by
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,ok⟩ := reach i
    exact ⟨c,ok.fit (bound i)⟩
  refine (covers.compact pos).pass ?_ ?_ Y (Set.Subset.refl _)
  · rintro _ ⟨i,rfl⟩
    exact (reach i).choose_spec.replayed
  rintro _ ⟨i,rfl⟩
  exact (reach i).choose_spec.clear

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
