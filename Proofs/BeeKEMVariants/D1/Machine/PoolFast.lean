module

public import Proofs.BeeKEMVariants.D1.Machine.PoolFootprint
public import Proofs.BeeKEMVariants.D1.Index.TreeFast

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M peak : ℕ} {g h : Variants.C1.History (Fin M)} {s t : View}
    {idx : Range.Index} {a : Item M} {f : RosterTree.Generation (Key M)}
    {p : Table M} {m : Memory M} {next : RosterTree.Fast.Table M}

def fast (p : Table M) (f : RosterTree.Generation (Key M)) (next : RosterTree.Fast.Table M)
    (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) :=
  let old := read p (query a)
  RosterTree.Fast.execute f next idx (fun _ ↦ old) ds a

theorem fast_eq (p : Table M) (f : RosterTree.Generation (Key M))
    (next : RosterTree.Fast.Table M) (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) :
    fast p f next idx ds a = RosterTree.Fast.execute f next idx (read p) ds a := by
  unfold fast RosterTree.Fast.execute
  rw [plan_one]

theorem Linked.fast_step (before : Linked p f g s peak) (data : Holds p m f.root)
    (order : RosterTree.Fast.Linked f next g s)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (result : HotRoster.Result g s idx a h t) :
    let old := read p (query a)
    let out := fast p f next idx (drops g s) a
    let ed := plan idx (fun _ ↦ old) (drops g s) a
    let table := take p ed out.info.emitted
    let extra := RosterTree.rebuildFor idx a
    let prev := (Roster.roster g s).card
    let now := (Roster.roster h t).card
    Runs (readCode (query a)) p p old 3 0 ∧
      Linked table out.info.live h t (max peak now) ∧
      RosterTree.Fast.Linked out.info.live out.links h t ∧
      Runs (takeCode ed out.info.emitted) p table () (reads now extra) (writes now extra) ∧
      out.info.frames ≤ RosterTree.Fast.budget prev now extra ∧
      ∃ d, Written table m out.info.live.root d (fieldBudget prev now extra) := by
  dsimp only
  rw [fast_eq,← plan_one]
  obtain ⟨linked,ram,_,fields⟩ := before.commit_fields data rep result
  have same := RosterTree.Fast.execute_same order idx (read p) (drops g s) a
  have facts := RosterTree.Fast.execute_spec order rep result
  rw [← before.same] at facts
  rw [← same.emitted,← same.live] at linked fields
  rw [← same.emitted] at ram
  exact ⟨read_cost before.past.exact.1 _,linked,facts.1,ram,facts.2,fields⟩

theorem Written.pool_charge {prev now : ℕ} {extra : Bool} {d : Changes M}
    (paper : Written p m f.root d (fieldBudget prev now extra)) :
    3 + reads now extra + 2*(d.emit []).1.length ≤
        (if extra then 4 + 4*now else 5 + 6*RosterTree.levels prev) ∧
    writes now extra + (d.emit []).1.length ≤
        (if extra then 1 + 4*now else 3 + 3*RosterTree.levels prev) := by
  have le := paper.size
  cases extra <;> simp only [fieldBudget,reads,writes,Bool.false_eq_true,ite_false,
    ite_true] at le ⊢ <;> omega

theorem retire (p : Table M) (f : RosterTree.Generation (Key M))
    (next : RosterTree.Fast.Table M) (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M)
    (extra : RosterTree.rebuildFor idx a = true) :
    let out := fast p f next idx ds a
    let ed := plan idx (fun _ ↦ read p (query a)) ds a
    let table := take p ed out.info.emitted
    out.info.returned = some f ∧ table.h.epoch = p.h.epoch+1 ∧
      ∀ token : Ref, token.epoch ≤ p.h.epoch → token.atEpoch table.h.epoch = none := by
  dsimp only [fast,RosterTree.Fast.execute]
  rw [ite_eq_left extra]
  exact ⟨rfl,rebuild_epoch _ _,old_ref_invalid p _⟩

theorem seed (g : Variants.C1.History (Fin M)) (s : View) (m : Memory M)
    (next : RosterTree.Fast.Table M) :
    let xs := rows g s
    let tree : RosterTree.Generation (Key M) := ⟨1,(RosterTree.build xs).1⟩
    let pool := rebuild empty (entries xs)
    let n := (Roster.roster g s).card
    let links := (RosterTree.Links.wire RosterTree.Fast.slot next none xs).1
    Linked pool tree g s n ∧ RosterTree.Fast.Linked tree links g s ∧
    Runs (rebuildCode (entries xs)) empty pool () (1 + 2*n) (1 + 3*n) ∧
    Written pool m tree.root (Changes.all tree.root) n := by
  have wire := RosterTree.Fast.seed g s next 1
  have past := History.commit (History.start (U := Fin M) (V := ℕ)) (entries_unique g s)
  rw [Nat.zero_max] at past
  have linked : Linked (rebuild empty (entries (rows g s)))
      ⟨1,(RosterTree.build (rows g s)).1⟩ g s (Roster.roster g s).card := by
    refine ⟨wire.tree,?_,rebuild_epoch _ _,rebuild_reads valid_empty g s⟩
    simpa only [entries_length,length_rows] using past
  dsimp only
  refine ⟨linked,wire,?_,?_⟩
  · have run := (valid_empty (U := Fin M) (V := ℕ)).rebuild_cost (entries_unique g s)
    rw [entries_length] at run
    exact run
  · obtain ⟨sz,ok,cost⟩ := linked.rebuild_fields m
    refine ⟨sz.le,?_,ok,cost⟩
    rw [Changes.emit_spec]
    simp only [Changes.emit_spec,List.append_nil] at sz
    exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 sz.le)

end BeeKEMVariants.Dynamic.D1Pool
