module

public import Proofs.BeeKEM.PPT.Frontier.LayerLog

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

variable {S : Setup P bits} {t : Seat m q r} {f : MapKey (P t.z) (bits t.z)}
    {v : t.Scene P bits} {R : Levels.Profile (m t.z) (q t.z)}
    {st : Public.State (User (m t.z)) (P t.z)} {i : Nat}
    {log : List (Query (User (m t.z)))} {win : Bool}

open Inspect

theorem reached_entries (h : reached t S f v R st i log win) (le : log.length ≤ q t.z + 1) :
    (∀ e ∈ log, (queryCode e).length ≤ entryBudget (m t.z) (q t.z)) ∧ i ≤ log.length := by
  unfold reached at h
  induction h with
  | start => exact ⟨(fun _ he ↦ nomatch he), le_rfl⟩
  | @after s i log win prior req ih =>
    rw [List.length_append, List.length_singleton] at le ⊢
    have bound : log.length ≤ q t.z + 1 := Nat.le_of_succ_le le
    obtain ⟨old, count⟩ := ih bound
    refine ⟨fun e he ↦ ?_,Nat.add_le_add count ?_⟩
    · rcases List.mem_append.mp he with mem | mem
      · exact old e mem
      · rw [List.mem_singleton.mp mem]
        unfold trialGame game
        exact within_entry _ _ _ _ _ _ _ _ _ _ req (reached_within prior) bound
    · cases req <;> simp [Request.cost]

theorem reached_size (h : reached t S f v R st i log win) (le : log.length ≤ q t.z + 1) :
    (logCode log).length ≤ logBudget (m t.z) (q t.z) ∧ i ≤ q t.z + 1 := by
  obtain ⟨entries, count⟩ := reached_entries h le
  refine ⟨listBudget_le (by simpa using le) ?_,count.trans le⟩
  intro x hx
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hx
  exact entries e mem

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
