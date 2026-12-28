module

public import Proofs.BeeKEMVariants.D1.Machine.DirtyEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster
open D1Pool (Table Linked Memory Holds Runs Written)

variable {p : Table M} {f : RosterTree.Generation (Key M)}
    {next : RosterTree.Fast.Table M} {idx : Range.Index} {a : Item M}
    {g h : Variants.C1.History (Fin M)} {s t : View} {peak : ℕ} {m : Memory M}

structure Update (M : ℕ) where
  tag : ℕ
  part : Part M
  links : RosterTree.Fast.Table M
  emitted : Option (List (Key M))
  returned : Option (RosterTree.Generation (Key M))
  aux : ℕ

def Update.live (u : Update M) : RosterTree.Generation (Key M) := ⟨u.tag,u.part.tree⟩

def edit (p : Table M) (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) :=
  let old := D1Pool.read p (D1Pool.query a)
  plan idx (fun _ ↦ old) ds a

def execute (f : RosterTree.Generation (Key M)) (next : RosterTree.Fast.Table M)
    (e : Edit M) (extra : Bool) (cut : ℕ) : Update M :=
  if extra then
    let v := RosterTree.Fast.rebuild f next cut e
    ⟨v.info.live.tag,sweep v.info.live.root,v.links,v.info.emitted,
      v.info.returned,v.info.frames⟩
  else
    let z := RosterTree.Fast.patch f next e
    ⟨f.tag,single e f.root,z.1,none,none,z.2⟩

def actual (p : Table M) (f : RosterTree.Generation (Key M)) (next : RosterTree.Fast.Table M)
    (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) :=
  execute f next (edit p idx ds a) (RosterTree.rebuildFor idx a) a.past

theorem edit_eq (p : Table M) (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) :
    edit p idx ds a = plan idx (D1Pool.read p) ds a := (D1Pool.plan_one ..).symm

structure Same (u : Update M) (v : RosterTree.Fast.Updated M) : Prop where
  live : u.live = v.info.live
  links : u.links = v.links
  emitted : u.emitted = v.info.emitted
  returned : u.returned = v.info.returned
  aux : u.aux ≤ v.info.frames

theorem actual_same (p : Table M) (next : RosterTree.Fast.Table M)
    (idx : Range.Index) (ds : Fin M → ℕ) (a : Item M) (ok : RosterTree.Valid f.root) :
    Same (actual p f next idx ds a)
      (RosterTree.Fast.execute f next idx (D1Pool.read p) ds a) := by
  rw [actual,edit_eq]
  dsimp only [RosterTree.Fast.execute,execute]
  cases RosterTree.rebuildFor idx a with
  | true =>
    constructor
    · simp only [ite_true,Update.live,sweep_eq]
    · rfl
    · rfl
    · rfl
    · exact le_rfl
  | false =>
    constructor
    · simp only [Bool.false_eq_true,ite_false,Update.live,RosterTree.Fast.reviseOne,
        RosterTree.revise,(single_ok ok.bal _).eq]
    · rfl
    · rfl
    · rfl
    · exact Nat.le_add_left _ _

def readLimit (prev now : ℕ) (extra : Bool) :=
  if extra then 4*now+1 else 15*RosterTree.levels prev

structure Prices (u : Update M) (prev now : ℕ) (extra : Bool) : Prop where
  auxiliary : u.aux ≤ RosterTree.Fast.budget prev now extra
  constructed : u.part.made ≤ D1Pool.fieldBudget prev now extra
  opened : u.part.reads ≤ readLimit prev now extra

structure Updated (p : Table M) (m : Memory M) (u : Update M)
    (g : Variants.C1.History (Fin M)) (s : View) (peak prev : ℕ) (extra : Bool) : Prop where
  pool : Linked p u.live g s peak
  online : RosterTree.Fast.Linked u.live u.links g s
  prices : Prices u prev (Roster.roster g s).card extra
  write : Written p m u.live.root u.part.log
    (D1Pool.fieldBudget prev (Roster.roster g s).card extra)

theorem actual_state (before : Linked p f g s peak)
    (order : RosterTree.Fast.Linked f next g s)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (result : HotRoster.Result g s idx a h t) :
    let u := actual p f next idx (drops g s) a
    let ed := edit p idx (drops g s) a
    let table := D1Pool.take p ed u.emitted
    let extra := RosterTree.rebuildFor idx a
    let prev := (Roster.roster g s).card
    let now := (Roster.roster h t).card
    Linked table u.live h t (max peak now) ∧
      RosterTree.Fast.Linked u.live u.links h t ∧
      Runs (D1Pool.takeCode ed u.emitted) p table ()
        (D1Pool.reads now extra) (D1Pool.writes now extra) ∧
      u.aux ≤ RosterTree.Fast.budget prev now extra := by
  obtain ⟨linked,cost,_⟩ := before.next rep result
  have one := actual_same p next idx (drops g s) a before.tree.valid
  have two := RosterTree.Fast.execute_same order idx (D1Pool.read p) (drops g s) a
  have live := one.live.trans two.live
  have emit := one.emitted.trans two.emitted
  have ready := RosterTree.Fast.execute_spec order rep result
  rw [← before.same] at ready
  rw [← emit,← live] at linked
  rw [← emit] at cost
  dsimp only
  rw [edit_eq]
  exact ⟨linked,by rw [one.live,one.links]; exact ready.1,cost,one.aux.trans ready.2⟩

theorem ordinary_fields {u : Update M} {ed : Edit M} {peak' : ℕ}
    (before : Linked p f g s peak) (data : Holds p m f.root)
    (safe : Edit.Compatible (D1Pool.read p) ed)
    (valid : Edit.Valid (RosterTree.keys f.root) ed)
    (tree : u.part = single ed f.root)
    (after : Linked (D1Pool.revise p ed) u.live h t peak') :
    u.part.made ≤ 3*RosterTree.levels (Roster.roster g s).card ∧
    u.part.reads ≤ 15*RosterTree.levels (Roster.roster g s).card ∧
    Written (D1Pool.revise p ed) m u.live.root u.part.log
      (3*RosterTree.levels (Roster.roster g s).card) := by
  obtain ⟨delta,made,reads⟩ := single_delta before.tree.valid valid
  have change : Delta f.root u.live.root u.part.log (3*RosterTree.levels f.root.size) := by
    rw [Update.live,tree]
    dsimp only
    rw [(single_ok before.tree.valid.bal ed).eq]
    exact delta
  obtain ⟨holds,charge⟩ := change.write before data safe after
  rw [← before.tree.count]
  refine ⟨tree ▸ made,tree ▸ reads,?_⟩
  constructor
  · rw [Changes.emit_spec,List.append_nil]
    exact change.size
  · rw [Changes.emit_spec]
    exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 change.size)
  · rw [Changes.emit_spec,List.append_nil]
    exact holds
  · rw [Changes.emit_spec,List.append_nil]
    exact charge

theorem rebuilt_fields {u : Update M}
    (after : Linked p u.live h t peak) (tree : u.part = sweep u.live.root)
    (m : Memory M) :
    u.part.made = (Roster.roster h t).card ∧
    u.part.reads = 4*(Roster.roster h t).card+1 ∧
    Written p m u.live.root u.part.log (Roster.roster h t).card := by
  obtain ⟨len,ok,cost⟩ := after.rebuild_fields m
  rw [tree,sweep_eq,after.tree.listed,length_rows]
  refine ⟨rfl,rfl,?_,?_,ok,cost⟩
  · exact len.le
  · rw [Changes.emit_spec]
    simp only [Changes.emit_spec,List.append_nil] at len
    exact Nat.succ_le_succ (Nat.mul_le_mul_left 2 len.le)

theorem execute_sweep (f : RosterTree.Generation (Key M)) (next : RosterTree.Fast.Table M)
    (ed : Edit M) (cut : ℕ) :
    (execute f next ed true cut).part = sweep (execute f next ed true cut).live.root := by
  simp only [execute,ite_true,Update.live,sweep_eq]

theorem step (before : Linked p f g s peak) (data : Holds p m f.root)
    (order : RosterTree.Fast.Linked f next g s)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (result : HotRoster.Result g s idx a h t) :
    let x := D1Pool.query a
    let u := actual p f next idx (drops g s) a
    let ed := edit p idx (drops g s) a
    let table := D1Pool.take p ed u.emitted
    let extra := RosterTree.rebuildFor idx a
    let prev := (Roster.roster g s).card
    let now := (Roster.roster h t).card
    Runs (D1Pool.readCode x) p p (D1Pool.read p x) 3 0 ∧
      Runs (D1Pool.takeCode ed u.emitted) p table () (D1Pool.reads now extra)
        (D1Pool.writes now extra) ∧
      Updated table m u h t (max peak now) prev extra := by
  obtain ⟨linked,chain,cost,aux⟩ := actual_state before order rep result
  dsimp only
  refine ⟨D1Pool.read_cost before.past.exact.1 _,cost,?_⟩
  let u := actual p f next idx (drops g s) a
  let ed := edit p idx (drops g s) a
  cases extra : RosterTree.rebuildFor idx a with
  | true =>
    have tree : u.part = sweep u.live.root := by
      unfold u actual
      rw [extra]
      exact execute_sweep ..
    obtain ⟨n,r,w⟩ := rebuilt_fields linked tree m
    rw [extra] at aux
    exact ⟨linked,chain,⟨aux,n.le,r.le⟩,w⟩
  | false =>
    have singleBranch : u.part = single ed f.root ∧ u.emitted = none := by
      simp [u,actual,execute,extra,ed]
    have valid : Edit.Valid (RosterTree.keys f.root) ed := by
      have full : kept idx (rows g s) a = (rows g s,0) := by
        rw [kept,cut]
        exact ite_eq_right (Bool.eq_false_iff.mp extra)
      have v := plan_valid rep a
      rw [full] at v
      unfold ed
      rw [before.tree.listed,edit_eq,before.same]
      exact v
    have safe : Edit.Compatible (D1Pool.read p) ed := by
      unfold ed
      rw [edit_eq]
      exact compatible ..
    rw [extra] at aux
    have post : Linked (D1Pool.revise p ed) u.live h t
        (max peak (Roster.roster h t).card) := by
      have plain : D1Pool.take p ed u.emitted = D1Pool.revise p ed := by
        rw [singleBranch.2,D1Pool.take]
      rw [← plain]
      exact linked
    obtain ⟨n,r,w⟩ := ordinary_fields before data safe valid singleBranch.1 post
    refine ⟨linked,chain,⟨aux,n,r⟩,?_⟩
    have emit : (actual p f next idx (drops g s) a).emitted = none := singleBranch.2
    rw [emit,D1Pool.take]
    exact w

end BeeKEMVariants.Dynamic.D1Dirty
