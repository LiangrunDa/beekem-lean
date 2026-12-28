module

public import Proofs.BeeKEMVariants.D1.Tables.RosterRows

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

inductive Edit (M : Nat) where
  | keep
  | drop (k : Key M)
  | add (k : Key M)

namespace Edit

def apply : Edit M → List (Key M) → List (Key M)
  | .keep, xs => xs
  | .drop k, xs => xs.erase k
  | .add k, xs => xs.orderedInsert (· ≤ ·) k

def Valid (xs : List (Key M)) : Edit M → Prop
  | .add k => k ∉ xs
  | _ => True

theorem length (e : Edit M) (xs : List (Key M)) :
    xs.length ≤ (e.apply xs).length + 1 ∧ (e.apply xs).length ≤ xs.length+1 := by
  cases e with
  | keep => exact ⟨Nat.le_succ _,Nat.le_succ _⟩
  | drop k =>
    rw [apply]
    by_cases h : k ∈ xs
    · rw [List.length_erase_of_mem h]
      omega
    rw [List.erase_of_not_mem h]
    omega
  | add k =>
    rw [apply,List.orderedInsert_length]
    omega

private theorem strict {xs : List (Key M)} (le : xs.Pairwise (· ≤ ·)) (nd : xs.Nodup) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp le
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    exact List.pairwise_cons.mpr ⟨fun b hb ↦ lt_of_le_of_ne (first b hb)
      (fun e ↦ absent (e.symm ▸ hb)), ih rest tail⟩

theorem sorted {xs : List (Key M)} (ord : xs.Pairwise (· < ·)) {e : Edit M} (ok : Valid xs e) :
    (e.apply xs).Pairwise (· < ·) := by
  cases e with
  | keep => exact ord
  | drop k => exact ord.erase k
  | add k =>
    apply strict
    · exact (ord.imp fun {_ _} h ↦ h.le).orderedInsert k xs
    exact (List.perm_orderedInsert (· ≤ ·) k xs).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨ok,ord.nodup⟩)

def remove (old : Fin M → Option Nat) (x : Fin M) : Edit M :=
  match old x with
  | some t => .drop (key t x)
  | none => .keep

def activate (old : Fin M → Option Nat) (x : Fin M) (t : Nat) (pass : Bool) : Edit M :=
  if pass && (old x).isNone then .add (key t x) else .keep

variable {old : Fin M → Option Nat} {xs : List (Key M)}

def Aligned (old : Fin M → Option Nat) (xs : List (Key M)) :=
  ∀ k ∈ xs, old (user k) = some (stamp k)

theorem remove_valid (x : Fin M) : Valid xs (remove old x) := by
  unfold remove
  cases old x <;> trivial

theorem remove_mem (agree : Aligned old xs) (nd : xs.Nodup) (x : Fin M) (k : Key M) :
    k ∈ (remove old x).apply xs ↔ k ∈ xs ∧ user k ≠ x := by
  unfold remove
  cases hit : old x with
  | none =>
    change k ∈ xs ↔ _
    refine ⟨fun h ↦ ⟨h,?_⟩, fun h ↦ h.1⟩
    intro eq
    have ev := agree k h
    rw [eq,hit] at ev
    contradiction
  | some t =>
    rw [apply,nd.mem_erase_iff]
    constructor
    · rintro ⟨ne,h⟩
      refine ⟨h,fun eq ↦ ne ((key_eq_iff ..).mpr ⟨?_,eq⟩)⟩
      have ev := agree k h
      rw [eq,hit] at ev
      exact (Option.some.inj ev).symm
    exact fun h ↦ ⟨fun eq ↦ h.2 ((key_eq_iff ..).mp eq).2,h.1⟩

theorem activate_valid (agree : Aligned old xs) (x : Fin M) (t : Nat) (pass : Bool) :
    Valid xs (activate old x t pass) := by
  unfold activate
  split
  · rename_i h
    intro mem
    have e := agree _ mem
    rw [user_key,stamp_key] at e
    simp [e] at h
  trivial

theorem activate_mem (old : Fin M → Option Nat) (xs : List (Key M))
    (x : Fin M) (t : Nat) (pass : Bool) (k : Key M) :
    k ∈ (activate old x t pass).apply xs ↔
      k ∈ xs ∨ (pass = true ∧ old x = none ∧ k = key t x) := by
  unfold activate
  cases pass <;> cases old x <;> simp [apply,List.mem_orderedInsert,or_comm]

end Edit

theorem aligned (real : Bool) (p : Nat) :
    Edit.Aligned (binding g s) (cut real (size g.event s) p (rows g s)).1 := by
  intro k hk
  rw [binding_at,key_user]
  exact ((cut_mem real p k).mp hk).1

end BeeKEMVariants.Dynamic.HotRoster
