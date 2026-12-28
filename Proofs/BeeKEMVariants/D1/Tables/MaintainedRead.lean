module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedJoint

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

def Local.row (l : Local M) (a y : Fin M) :=
  Permit.row (l.homes a) y (D1Pool.read (l.sites a).store.pool y)

structure Exact (l : Local M) (φ : Slots M) (n : Nat) : Prop where
  sites : Correct l.sites (tr.base n).state.hist φ
  homes : l.homes = Home.cache tr n
  peak : ∀ x, (l.sites x).capacity = Maintained.peak tr n x

theorem exactAt (n : Nat) (le : n ≤ Q) (src : Fits tr φ tape n) :
    Exact tr (localAt tr φ tape n) φ n := by
  rw [joint tr n le src]
  obtain ⟨good,cap⟩ := maintained tr n le src
  exact ⟨good,rfl,cap⟩

variable {l : Local M}

theorem Exact.seat (ok : Exact tr l φ n) (x y : Fin M) :
    let g := (tr.base n).state.hist
    let p := (l.sites x).store.pool
    D1Pool.Runs (D1Pool.readCode y) p p (Permit.seat g (g.inbox x) y) 3 0 :=
  (ok.sites x).ready.pool.binding_cost _

theorem Exact.read (ok : Exact tr l φ q.val) : l.row = Home.rows tr q := by
  funext a y
  rw [Local.row,ok.homes,(ok.sites a).ready.pool.same,Home.rows,tr.old]
  rfl

theorem Exact.snapshot (ok : Exact tr l φ n) (x : Fin M) :
    let g := (tr.base n).state.hist
    let z := l.sites x
    z.snapshot.1 = (Stage.listAt g (g.inbox x)).map (φ x) ∧
      z.snapshot.2 ≤ 4*people g x + 3 := (ok.sites x).snapshot

theorem Exact.current (ok : Exact tr l φ n) (x y : Fin M) :
    let g := (tr.base n).state.hist
    (l.sites x).current y = (Roster.address g (g.inbox x) y).map (φ x) :=
  (ok.sites x).current _

theorem Exact.permit (ok : Exact tr l φ q.val) (cmd : tr.cmd q = .inr r) :
    (Permit.reads r).length ≤ 2 ∧
    ∀ e, (tr.idx q).plan (tr.cmd q) = .publish e ↔ Permit.permit l.row r = some e := by
  refine ⟨Permit.reads_le _,fun _ ↦ Home.permit_at tr cmd ?_⟩
  intro p _
  rw [ok.read tr]

theorem Exact.dispatch (ok : Exact tr l φ q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .publish e) :
    ∃ r d, tr.cmd q = .inr r ∧ (Permit.reads r).length ≤ 2 ∧
      Permit.dispatch r (l.homes e.author).tally.size l.row = some (e,Home.issued tr q e,d) ∧
      Home.cache tr (q.val+1) =
        Function.update l.homes e.author (Permit.write (l.homes e.author) d) := by
  obtain ⟨req,cmd,cost,go⟩ := Home.dispatched tr hit
  obtain ⟨d,h,res⟩ := go l.row (fun _ _ ↦ by rw [ok.read tr])
  rw [ok.homes]
  exact ⟨req,d,cmd,cost,h,res⟩

theorem Exact.route (ok : Exact tr l φ q.val) (cmd : tr.cmd q = .inr (.deliver a j x))
    (idx : (tr.idx q).state.index a j = some i) (full : Home.Ordinary tr q x i) :
    ∃ b req e, Home.Origin tr q.val i b req e ∧ (a,j) = (e.author,Home.address tr b e) ∧
      (Permit.touches x (Home.issued tr b e)).length = 3 ∧
      ∀ done, done = decide (i ∈ (tr.idx q).state.hist.inbox x) →
        let o := Permit.route x (Home.issued tr b e) done (l.homes x).tally.size (l.row x)
        (tr.idx q).plan (tr.cmd q) = (if o.isSome then .receive x i else .deny) ∧
          Home.cache tr (q.val+1) =
            o.elim l.homes (fun d ↦ Function.update l.homes x (Permit.write (l.homes x) d)) := by
  obtain ⟨b,req,e,origin,same,_,reads,go⟩ := Home.routed tr cmd idx full
  refine ⟨b,req,e,origin,same,reads,?_⟩
  intro done tracked
  rw [ok.homes]
  exact go done tracked (l.row x) (fun _ _ ↦ by rw [ok.read tr])

end BeeKEMVariants.Dynamic.Maintained
