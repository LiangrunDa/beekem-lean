module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorInterval
public import Proofs.BeeKEM.Security.LiveBroadcastCommon

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

def invited (x : User m) : Query (User m) → Prop
  | .create u _ | .add _ u _ => u = x
  | _ => False

theorem warm_invited (mem : y ∈ warmLog a w p) (born : invited x y) : x = a := by
  induction p with
  | zero => rw [warmLog,List.mem_singleton] at mem; subst y; exact Eq.symm born
  | succ p ih =>
    rw [warmLog] at mem
    rcases List.mem_append.mp mem with left|right
    · rcases List.mem_append.mp left with before|now
      · exact ih before
      rw [List.mem_singleton] at now
      subst y
      contradiction
    · split at right
      · rw [List.mem_singleton] at right
        subst y
        contradiction
      · contradiction

theorem setup_invited (mem : y ∈ Growing.RepeatedRecovery.setupLog a b p w xs)
    (born : invited x y) : x ∈ team := by
  induction xs with
  | nil =>
    rw [Growing.RepeatedRecovery.setupLog,baseLog] at mem
    rcases List.mem_append.mp mem with left|right
    · rcases List.mem_append.mp left with prior|add
      · simp [warm_invited prior born]
      simp [addedLog,deliveries] at add
      rcases add with rfl|rfl
      · simp [show b = x from born]
      · contradiction
    · simp [sentLog,deliveries] at right
      rcases right with rfl|rfl <;> contradiction
  | cons v xs ih =>
    rw [Growing.RepeatedRecovery.setupLog] at mem
    rcases List.mem_append.mp mem with prev|new
    · simpa only [List.mem_cons] using (show x = a ∨ x = b ∨ x = v ∨ x ∈ xs from by
        simp only [List.mem_cons] at ih
        exact (ih prev).imp_right (Or.imp_right Or.inr))
    · rcases List.mem_cons.mp new with rfl|h
      · simp [show v = x from born]
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      contradiction

theorem invited_in_team (mem : y ∈ Broadcast.log a b xs p r w z)
    (born : invited x y) : x ∈ team := by
  simp only [Broadcast.log,Broadcast.sessionLog,List.mem_append] at mem
  rcases mem with ((setup | (round | relay)) | moves) | leaks
  · exact setup_invited setup born
  · obtain ⟨⟨s,e⟩,_,h⟩ := List.mem_flatMap.mp round
    simp [receipt] at h
    rcases h with rfl|rfl <;> contradiction
  · obtain ⟨⟨_,_⟩,_,h⟩ := List.mem_flatMap.mp relay
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    contradiction
  · obtain ⟨_,_,_,rfl⟩ := Broadcast.moves_only moves
    contradiction
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp leaks
    contradiction

variable (reached : Broadcast.Reached P a b xs p r w t.dag t.log)
    (room : edge p xs.length ≤ q+1)

include reached room

theorem target_marked {e : Nat} (hit : (x,e) ∈ (team).zipIdx startOp) :
    ∃ i : Wide.Slot q, i.val+1 = e ∧ Common.Targets (Common.all m) t.log i ∧
      Query.update x (i.val+1) ∈ t.log := by
  obtain ⟨lo,hi,_⟩ := List.mem_zipIdx hit
  rw [List.length_cons,List.length_cons] at hi
  have le : e ≤ q+1 := by unfold edge at room; omega
  let i := Repeated.slot q e
  have eq : i.val+1 = e := by
    rw [show i = Repeated.slot q e from rfl,Repeated.slot_val le]
    unfold Growing.RepeatedRecovery.target at lo
    omega
  obtain ⟨ask,up⟩ := reached.event hit
  refine ⟨i,eq,?_⟩
  rw [Common.Targets,eq]
  exact ⟨⟨⟨_,_,rfl,ask⟩,_,up⟩,up⟩

theorem participants (log : EntryLog t.dag t.log) :
    people t.log (Common.least q (Common.all m) t) = (team).toFinset := by
  ext x
  rw [List.mem_toFinset]
  constructor
  · intro mem
    obtain ⟨z,eq,_⟩ := reached.shape
    rcases participant log mem with creator|⟨u,e,add⟩
    · rw [eq] at creator
      exact invited_in_team creator rfl
    · rw [eq] at add
      exact invited_in_team add rfl
  · intro mem
    obtain ⟨e,hit⟩ := Broadcast.event mem startOp
    obtain ⟨_,_,active,up⟩ := target_marked reached room hit
    exact target_owner active up

theorem front (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) :
    count q k (Common.all m) t true = (team).length := by
  have valid := (range_of_reached (tr := t) reached).valid room log.toActual safe
  rw [positive_count valid (.interval (some a) (low q p) (high q p xs.length)),participants reached room log,
    List.toFinset_card_of_nodup reached.unique]

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
