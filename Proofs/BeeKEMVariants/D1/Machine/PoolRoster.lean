module

public import Proofs.BeeKEMVariants.D1.Machine.PoolBuild
public import Proofs.BeeKEMVariants.D1.Tables.RosterReverse
public import Proofs.BeeKEMVariants.D1.Index.TreeOnline

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M n peak : ℕ} {g h : Variants.C1.History (Fin M)} {s t : View}
    {idx : Range.Index} {a : Item M} {f : RosterTree.Generation (Key M)}
    {e : Edit M}

abbrev Table (M : ℕ) := State (Fin M) ℕ

variable {p : Table M}

def entries (xs : List (Key M)) : List (Fin M × ℕ) :=
  xs.map fun k ↦ (user k,stamp k)

theorem entries_mem (xs : List (Key M)) (x : Fin M) (j : ℕ) :
    (x,j) ∈ entries xs ↔ key j x ∈ xs := by
  rw [entries,List.mem_map]
  constructor
  · rintro ⟨k,mem,eq⟩
    have hk : k = key j x :=
      (key_eq_iff ..).mpr ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩
    exact hk ▸ mem
  · intro mem
    exact ⟨_,mem,rfl⟩

theorem entries_length (g : Variants.C1.History (Fin M)) (s : View) :
    (entries (rows g s)).length = (Roster.roster g s).card := by
  rw [entries,List.length_map,length_rows]

theorem entries_unique (g : Variants.C1.History (Fin M)) (s : View) :
    ((entries (rows g s)).map Prod.fst).Nodup := by
  rw [entries,List.map_map]
  refine (HotRoster.sorted g s).nodup.map_on ?_
  intro x hx y hy he
  change user x = user y at he
  have eq : stamp x = stamp y := by
    have ex := (rows_mem x).mp hx
    have ey := (rows_mem y).mp hy
    rw [he] at ex
    exact ex.2.symm.trans ey.2
  exact (key_eq_iff x (stamp y) (user y)).mpr ⟨eq,he⟩

theorem rebuild_reads (ok : Valid p n) (g : Variants.C1.History (Fin M)) (s : View) :
    read (rebuild p (entries (rows g s))) = binding g s := by
  funext x
  apply Option.eq_of_eq_some
  intro j
  rw [ok.read_rebuild (entries_unique g s),entries_mem,binding_at]

def revise (p : Table M) : Edit M → Table M
  | .keep => p
  | .drop k => erase p (user k)
  | .add k => add p (user k) (stamp k)

def reviseCode : Edit M → Op (Fin M) ℕ Unit
  | .keep => .done ()
  | .drop k => eraseCode (user k)
  | .add k => addCode (user k) (stamp k)

theorem revise_cost (ok : Valid p n) (e : Edit M) :
    Runs (reviseCode e) p (revise p e) () 2 3 := by
  cases e with
  | keep => exact .done
  | drop k => exact erase_cost ok _
  | add k => exact add_cost ok _ _

theorem revise_epoch (p : Table M) (e : Edit M) :
    (revise p e).h.epoch = p.h.epoch := by
  cases e with
  | keep | add => rfl
  | drop k =>
    rw [revise,erase]
    split <;> rfl

theorem revise_read (ok : Valid p n) (e : Edit M) :
    read (revise p e) = e.renew (read p) := by
  funext x
  cases e with
  | keep => rfl
  | drop k => rw [revise,read_erase ok,Edit.renew,Function.update_apply]
  | add k => rw [revise,read_add ok,Edit.renew,Function.update_apply]

theorem revise_history (past : History p (rows g s).length peak)
    (same : read p = binding g s) (ok : Edit.Compatible (binding g s) e) :
    History (revise p e) (e.apply (rows g s)).length
      (max peak (e.apply (rows g s)).length) := by
  have le := past.exact.1.le.trans past.exact.2.le
  cases e with
  | keep => simpa [revise,Edit.apply,max_eq_left le] using past
  | add k =>
    change binding g s (user k) = none at ok
    have fresh := (past.exact.1.locate_none (user k)).mpr (same ▸ ok)
    rw [revise,Edit.apply,List.orderedInsert_length]
    exact .insert past fresh
  | drop k =>
    change binding g s (user k) = some (stamp k) at ok
    have mem : k ∈ rows g s := (binding_at (stamp k)).mp ok
    have hit : (locate p (user k)).isSome = true := by
      cases hx : locate p (user k) with
      | some => rfl
      | none =>
        have h := (past.exact.1.locate_none (user k)).mp hx
        rw [same,ok] at h
        contradiction
    have step := History.drop (x := user k) past
    rw [hit,ite_eq_left rfl] at step
    rw [revise,Edit.apply,List.length_erase_of_mem mem,max_eq_left (by omega)]
    exact step

def take (p : Table M) (e : Edit M) : Option (List (Key M)) → Table M
  | none => revise p e
  | some xs => rebuild p (entries xs)

def takeCode (e : Edit M) : Option (List (Key M)) → Op (Fin M) ℕ Unit
  | none => reviseCode e
  | some xs => rebuildCode (entries xs)

def reads (n : ℕ) (extra : Bool) := if extra then 1 + 2*n else 2
def writes (n : ℕ) (extra : Bool) := if extra then 1 + 3*n else 3

structure Linked (p : Table M) (f : RosterTree.Generation (Key M))
    (g : Variants.C1.History (Fin M)) (s : View) (peak : ℕ) : Prop where
  tree : RosterTree.Matches f g s
  past : History p (rows g s).length peak
  synced : p.h.epoch = f.tag
  same : read p = binding g s

theorem Linked.binding_cost (link : Linked p f g s peak) (x : Fin M) :
    Runs (readCode x) p p (binding g s x) 3 0 := by
  rw [← link.same]
  exact read_cost link.past.exact.1 x

theorem Linked.capacity (link : Linked p f g s peak) : p.h.cap = peak :=
  link.past.exact.2

theorem Linked.empty {f : RosterTree.Generation (Key M)} {g : Variants.C1.History (Fin M)}
    {s : View} (tree : RosterTree.Matches f g s) (tag : f.tag = 0) (no : rows g s = []) :
    Linked empty f g s 0 := by
  refine ⟨tree,by rw [no]; exact .start,tag.symm,?_⟩
  funext x
  apply Option.ext
  intro j
  rw [binding_at,no]
  simp [read,locate,D1Pool.empty,Ref.atEpoch]

theorem Linked.next (link : Linked p f g s peak)
    (rep : Range.Index.Represents g.dag g.event s idx)
    (result : HotRoster.Result g s idx a h t) :
    let out := RosterTree.run f idx (read p) (drops g s) a
    let ed := plan idx (read p) (drops g s) a
    let next := take p ed out.emitted
    let n := (Roster.roster h t).card
    let extra := RosterTree.rebuildFor idx a
    Linked next out.live h t (max peak n) ∧
      Runs (takeCode ed out.emitted) p next () (reads n extra) (writes n extra) ∧
      out.frames ≤ RosterTree.budget (Roster.roster g s).card n extra := by
  rw [link.same]
  obtain ⟨tr,mat,cost⟩ := RosterTree.run_spec link.tree rep result
  dsimp only
  refine ⟨?_,?_,cost⟩
  · cases flag : RosterTree.rebuildFor idx a with
    | true =>
      obtain ⟨tag,_,emit⟩ := tr.extra flag
      rw [emit,take]
      refine ⟨mat,?_,?_,rebuild_reads link.past.exact.1 h t⟩
      · have past := History.commit link.past (entries_unique h t)
        rw [entries_length] at past
        rw [length_rows]
        exact past
      · rw [rebuild_epoch,link.synced,tag]
    | false =>
      obtain ⟨tag,_,emit⟩ := tr.ordinary flag
      rw [emit,take]
      have full : kept idx (rows g s) a = (rows g s,0) := by
        rw [kept,cut]
        exact ite_eq_right (Bool.eq_false_iff.mp flag)
      have eq := result.keys
      rw [step,full] at eq
      refine ⟨mat,?_,?_,?_⟩
      · have past := revise_history link.past link.same (compatible idx _ (drops g s) a)
        rw [eq] at past
        rw [← length_rows]
        exact past
      · rw [revise_epoch,link.synced,tag]
      · rw [revise_read link.past.exact.1,link.same,result.reverse full]
  · cases flag : RosterTree.rebuildFor idx a with
    | true =>
      rw [(tr.extra flag).2.2,take,takeCode,reads,writes,← entries_length]
      exact link.past.exact.1.rebuild_cost (entries_unique h t)
    | false =>
      rw [(tr.ordinary flag).2.2,take,takeCode]
      exact revise_cost link.past.exact.1 _

end BeeKEMVariants.Dynamic.D1Pool
