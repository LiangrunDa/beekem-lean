module

public import Proofs.BeeKEMVariants.D1.Paths.PathHot

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {Q M i : ℕ} {v : Version Q M} {c : Change}
  {pos : ℕ → Option ℕ} {addr : Fin M → Option ℕ}
  {g : Variants.C1.History (Fin M)} {a : Variants.C1.Event (Fin M)}
  {creator : Fin M} {r : Request (Fin M)} {db : Book Q M}

def bindOne (j : ℕ) : Variants.C1.Event (Fin M) → Option (Fin M × Option ℕ)
  | .join x | .update x => some (x,some j)
  | .grant .. => none
  | .remove _ x => some (x,none)

def readOne (addr : Fin M → Option ℕ) (row : Option (Fin M × Option ℕ)) (x : Fin M) :=
  match row with
  | none => addr x
  | some (y,new) => if x = y then new else addr x

theorem bindOne_spec (permit : Permit g creator r a)
    (tab : ∀ x, addr x = address g (g.inbox a.author) x) (x : Fin M) :
    readOne addr (bindOne g.rank a) x = address (g.publish a) (post g a) x := by
  rw [rebind_address permit,← tab]
  cases a <;> rfl

theorem shrink_live (permit : Permit g creator r a) (old : v.ok (roster g (g.inbox a.author)))
    (known : Change.shrink i = action g v a) : 2 ≤ v.n := by
  cases r with
  | add y x =>
    obtain rfl := (Policy.grant_iff.mp permit).2.2.2
    cases known
  | update x =>
    have row := Policy.update_row permit
    cases a with
    | join | update => cases known
    | _ => cases row
  | remove y x =>
    obtain rfl := (Policy.remove_iff.mp permit).2.2.2
    cases h : address g (g.inbox y) x with
    | none =>
      rw [action,h] at known
      cases known
    | some k =>
      rw [← old.count]
      exact two_of_remove permit h
  | _ => cases permit

theorem hot_station (q : Fin Q) (cat : Catalog g db) (permit : Permit g creator r a)
    (source : sourceVersion db g a.author = some v)
    (tab : ∀ x, addr x = address g (g.inbox a.author) x)
    (idx : D1Recovery.Index (tag Q M) v.n v.nodes pos) :
    let z := hot q g.rank v.n (v.nodes 1) addr pos a
    let w := publish db q g a
    let h := Nat.clog 2 (v.n+1)
    Published q v.n g.rank pos w z ∧
    (∀ i, z.change = .shrink i → 2 ≤ v.n) ∧
    (∀ x, readOne addr (bindOne g.rank a) x = address (g.publish a) (post g a) x) ∧
    (∀ x, let next := localStep v.n z.change a x (loc g (g.inbox a.author) v x)
          next = loc (g.publish a) (post g a) w x ∧
          ((∃ i, next = some i) ↔ Active (g.publish a).dag (g.publish a).event (post g a) x)) ∧
    z.steps + 1 ≤ 9+6*h ∧ z.writes + 1 ≤ 6+2*h := by
  obtain ⟨known,ok⟩ := hot_spec q cat permit source tab idx
  refine ⟨ok,fun _ eq ↦ shrink_live permit (cat.get source) (eq.symm.trans known),
    bindOne_spec permit tab,?_,?_,?_⟩
  · intro x
    have he := localStep_spec q cat permit source known x
    exact ⟨he,by rw [he]; exact loc_active (publish_ok q cat permit)⟩
  · have hs := ok.time.1
    omega
  have hw := ok.time.2.1
  omega

end BeeKEMVariants.Dynamic.D1Path
