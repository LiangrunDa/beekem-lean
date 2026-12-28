module

public import Proofs.BeeKEMVariants.D1.Index.TreeRoster
public import Proofs.BeeKEMVariants.D1.Tables.RosterSingle

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M n p : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
  {a : Item M} {idx : Range.Index} {f : Generation (Key M)}
  {e : Edit M} {real : Bool}

def budget (oldCount newCount : Nat) (rebuild : Bool) :=
  levels oldCount + if rebuild then 7 * newCount + 9 else 1

structure Transition (f : Generation (Key M)) (xs : List (Key M)) (rebuild : Bool)
    (out : Output M) : Prop where
  valid : Valid out.live.root
  equal : keys out.live.root = xs
  count : out.live.root.size = xs.length
  cost : out.frames ≤ budget f.root.size xs.length rebuild
  ordinary : rebuild = false → out.live.tag = f.tag ∧ out.returned = none ∧ out.emitted = none
  extra : rebuild = true → out.live.tag = f.tag + 1 ∧
    out.returned = some f ∧ out.emitted = some xs

theorem Transition.invalidate {xs : List (Key M)} {rebuild : Bool} {out : Output M}
    (tr : Transition f xs rebuild out) (hb : rebuild = true)
    (old : Handle (Key M)) (tag : old.tag ≤ f.tag) : resolve out.live old = none := by
  have eq := (tr.extra hb).1
  exact ite_eq_right (show old.tag ≠ out.live.tag by omega)

theorem change_spec (v : Valid f.root) (ok : Edit.Valid (cut real n p (keys f.root)).1 e) :
    Transition f (e.apply (cut real n p (keys f.root)).1)
      (exceptional real n p) (changeRoster f real n p e) := by
  unfold exceptional changeRoster cut at *
  by_cases ex : (real && decide (p < n)) = true
  · simp only [exceptional, ex, ite_true, ← scan_eq] at ok ⊢
    obtain ⟨valid, eq, tag, old, emit, cost⟩ := refresh_spec v ok
    refine ⟨valid, eq, ?_, cost, fun h ↦ False.elim (by contradiction), fun _ ↦ ⟨tag,old,emit⟩⟩
    rw [← keys_size valid.bal, eq]
  · have direct := Bool.eq_false_iff.mpr ex
    simp only [exceptional, direct, Bool.false_eq_true, ite_false] at ok ⊢
    obtain ⟨valid, eq, tag, old, emit, cost⟩ := revise_spec v ok
    refine ⟨valid, eq, ?_, cost, fun _ ↦ ⟨tag, old, emit⟩, fun h ↦ False.elim (by contradiction)⟩
    rw [← keys_size valid.bal, eq]

structure Matches (f : Generation (Key M)) (g : Variants.C1.History (Fin M)) (s : View) :
    Prop where
  valid : Valid f.root
  listed : keys f.root = rows g s

theorem Matches.count (h : Matches f g s) : f.root.size = (Roster.roster g s).card := by
  rw [← keys_size h.valid.bal, h.listed, length_rows]

def rebuildFor (idx : Range.Index) (a : Item M) :=
  exceptional a.event.structural idx.n a.past

def run (f : Generation (Key M)) (idx : Range.Index) (old : Fin M → Option Nat)
    (ds : Fin M → Nat) (a : Item M) : Output M :=
  let edit := plan idx old ds a
  changeRoster f a.event.structural idx.n a.past edit

theorem run_spec (before : Matches f g s) (rep : Range.Index.Represents g.dag g.event s idx)
    (result : Result g s idx a h t) :
    let out := run f idx (binding g s) (drops g s) a
    Transition f (rows h t) (rebuildFor idx a) out ∧ Matches out.live h t ∧
      out.frames ≤ budget (Roster.roster g s).card (Roster.roster h t).card (rebuildFor idx a) := by
  have ok := plan_valid rep a
  rw [kept, ← before.listed] at ok
  have tr := change_spec before.valid ok
  have eq := result.keys
  rw [step, kept, ← before.listed] at eq
  rw [eq] at tr
  exact ⟨tr, ⟨tr.valid, tr.equal⟩, by rw [← before.count, ← length_rows]; exact tr.cost⟩

theorem run_local {ev : Variants.C1.Event (Fin M)}
    (before : Matches f g (g.inbox ev.author))
    (rep : Range.Index.Represents g.dag g.event (g.inbox ev.author) idx) :
    let w := g.inbox ev.author
    let out := run f idx (binding g w) (drops g w) (localItem g ev)
    Matches out.live (g.publish ev) (Roster.post g ev) ∧ out.live.tag = f.tag ∧
      out.returned = none ∧ out.emitted = none ∧
      out.frames ≤ levels (Roster.roster g w).card + 1 := by
  have normal : rebuildFor idx (localItem g ev) = false := by
    simp [rebuildFor, exceptional, localItem, item, rep.count]
  obtain ⟨tr, mat, cost⟩ := run_spec before rep (issue rep)
  obtain ⟨tag, old, emit⟩ := tr.ordinary normal
  rw [normal] at cost
  exact ⟨mat, tag, old, emit, cost⟩

theorem run_arrival {i : Nat} (before : Matches f g s)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (sub : s ⊆ g.seen) (closed : g.dag.Closed s) (known : i ∈ g.seen)
    (fresh : i ∉ s) (ready : g.dag.past i ⊆ s) :
    let out := run f idx (binding g s) (drops g s) (incoming g i)
    let next := insert i s
    Matches out.live g next ∧
      out.frames ≤ budget (Roster.roster g s).card (Roster.roster g next).card
        (rebuildFor idx (incoming g i)) ∧
      (rebuildFor idx (incoming g i) = true →
        out.returned = some f ∧ out.emitted = some (rows g next)) := by
  obtain ⟨tr, mat, cost⟩ := run_spec before rep (arrival rep sub closed known fresh ready)
  exact ⟨mat, cost, fun ex ↦ (tr.extra ex).2⟩

def addresses (ls : Fin M → Nat) : List (Key M) → List Nat × Nat
  | [] => ([], 1)
  | k :: xs =>
    let out := addresses ls xs
    (ls (user k) :: out.1, out.2 + 1)

theorem addresses_spec (ls : Fin M → Nat) (xs : List (Key M)) :
    addresses ls xs = (read ls xs, xs.length + 1) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    rw [addresses, ih]
    rfl

def listAt (f : Generation (Key M)) (ls : Fin M → Nat) : List Nat × Nat :=
  let xs := collect (fun _ ↦ true) f.root
  let out := addresses ls xs.1
  (out.1, xs.2 + out.2)

theorem listAt_spec (h : Matches f g s) :
    (listAt f (last g s)).1 = Stage.listAt g s ∧
      (listAt f (last g s)).2 ≤ 4 * (Roster.roster g s).card + 3 := by
  obtain ⟨eq, cost⟩ := collect_all h.valid.bal
  rw [h.count] at cost
  simp only [listAt, addresses_spec, eq, h.listed, read_rows, length_rows, true_and]
  omega

theorem emitted_addresses (before : Matches f g s)
    (rep : Range.Index.Represents g.dag g.event s idx) (result : Result g s idx a h t)
    (ex : rebuildFor idx a = true) :
    let out := run f idx (binding g s) (drops g s) a
    out.emitted.map (addresses (rekey (last g s) a)) =
      some (Stage.listAt h t, (Roster.roster h t).card + 1) := by
  have tr := (run_spec before rep result).1
  dsimp only
  rw [(tr.extra ex).2.2, Option.map_some, addresses_spec, result.addr, read_rows, length_rows]

end BeeKEMVariants.Dynamic.RosterTree
