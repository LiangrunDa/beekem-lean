module

public import Proofs.BeeKEMVariants.D1.Machine.DirtyPath

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

variable {old t l r : T M} {k : Key M}

def insert (x : Key M) : T M → Part M
  | .leaf => finish 1 nil (fork 1 x nil nil)
  | .inner n k _ l r =>
    match RosterTree.wordCompare x k with
    | .lt =>
      let z := insert x l
      finish 1 z (turnL k z.tree r z.log .skip)
    | .gt =>
      let z := insert x r
      finish 1 z (turnR k l z.tree .skip z.log)
    | .eq => finish 1 nil (fork n x (ref l .skip) (ref r .skip))

def remove (x : Key M) : T M → Part M
  | .leaf => finish 1 nil nil
  | .inner _ k _ l r =>
    match RosterTree.wordCompare x k with
    | .lt =>
      let z := remove x l
      finish 1 z (turnR k z.tree r z.log .skip)
    | .gt =>
      let z := remove x r
      finish 1 z (turnL k l z.tree .skip z.log)
    | .eq => splice l r

def single (e : HotRoster.Edit M) (t : T M) : Part M :=
  match e with
  | .keep => ref t .skip
  | .drop k => remove k t
  | .add k => insert k t

theorem insert_ok (bal : t.Balanced) (src : RosterTree.Old old t) (x : Key M) :
    Built old (RosterTree.add x t).1 (RosterTree.add x t).2 (insert x t) := by
  induction t with
  | leaf =>
    exact ⟨rfl,.node (.leaf (c := 0)) (.leaf (c := 0)) (show 1 ≤ 3 by decide),
      show 1 ≤ 3 by decide,show 3 ≤ 15 by decide⟩
  | inner n k v l r hl hr =>
    rw [insert,← RosterTree.key_compare,RosterTree.add]
    cases @compare (Key M) (LinearOrder.toOrd) x k <;> dsimp only
    case lt =>
      have ok := hl bal.left src.left
      rw [ok.eq]
      have step := turnL_ok (RosterTree.add_bal bal.left x) bal.right
        ok.log (.reuse (c := 0) src.right) k
      exact ok.after step (show 1 ≤ 3 by decide) (by omega)
    case gt =>
      have ok := hr bal.right src.right
      rw [ok.eq]
      have step := turnR_ok bal.left (RosterTree.add_bal bal.right x)
        (.reuse (c := 0) src.left) ok.log k
      exact ok.after step (show 1 ≤ 3 by decide) (by omega)
    · exact ⟨rfl,.node (.reuse (c := 0) src.left) (.reuse (c := 0) src.right)
        (show 1 ≤ 3 by decide),show 1 ≤ 3 by decide,show 3 ≤ 15 by decide⟩

theorem remove_ok (bal : t.Balanced) (src : RosterTree.Old old t) (x : Key M) :
    Built old (RosterTree.dropKey x t).1 (RosterTree.dropKey x t).2 (remove x t) := by
  induction t with
  | leaf => exact ⟨rfl,.leaf,Nat.zero_le _,show 1 ≤ 15 by decide⟩
  | inner n k v l r hl hr =>
    rw [remove,← RosterTree.key_compare,RosterTree.dropKey]
    cases @compare (Key M) (LinearOrder.toOrd) x k <;> dsimp only
    case lt =>
      have ok := hl bal.left src.left
      rw [ok.eq]
      have step := turnR_ok (RosterTree.drop_bal bal.left x) bal.right
        ok.log (.reuse (c := 0) src.right) k
      exact ok.after step (show 1 ≤ 3 by decide) (by omega)
    case gt =>
      have ok := hr bal.right src.right
      rw [ok.eq]
      have step := turnL_ok bal.left (RosterTree.drop_bal bal.right x)
        (.reuse (c := 0) src.left) ok.log k
      exact ok.after step (show 1 ≤ 3 by decide) (by omega)
    · exact splice_ok bal.left bal.right src.left src.right

theorem single_ok (bal : t.Balanced) (e : HotRoster.Edit M) :
    Built t (RosterTree.single e t).1 (RosterTree.single e t).2 (single e t) := by
  cases e with
  | keep => exact ⟨rfl,.reuse .root,Nat.zero_le _,Nat.zero_le _⟩
  | drop k => exact remove_ok bal .root k
  | add k => exact insert_ok bal .root k

theorem single_delta {e : HotRoster.Edit M} (ok : RosterTree.Valid t) (allowed : HotRoster.Edit.Valid (RosterTree.keys t) e) :
    D1Pool.Delta t (RosterTree.single e t).1 (single e t).log (3 * RosterTree.levels t.size) ∧
    (single e t).made ≤ 3 * RosterTree.levels t.size ∧
    (single e t).reads ≤ 15 * RosterTree.levels t.size := by
  have log := single_ok ok.bal e
  have budget := (RosterTree.single_spec ok allowed).2.2
  exact ⟨(log.log.grow (Nat.mul_le_mul_left 3 budget)).delta,
    log.made.trans (Nat.mul_le_mul_left 3 budget),
    log.reads.trans (Nat.mul_le_mul_left 15 budget)⟩

def sweep (t : T M) : Part M :=
  match t with
  | .leaf => ⟨t,.skip,0,1⟩
  | .inner n k _ l r =>
    let a := sweep l
    let b := sweep r
    ⟨t,.node a.log (row n k l r) b.log,a.made+b.made+1,a.reads+b.reads+3⟩

theorem sweep_eq (t : T M) :
    sweep t = ⟨t,Changes.all t,(RosterTree.keys t).length,
      4*(RosterTree.keys t).length+1⟩ := by
  induction t with
  | leaf => rfl
  | inner n k v l r hl hr =>
    simp only [sweep,hl,hr,Changes.all,RosterTree.keys_node,List.length_append,
      List.length_cons,Part.mk.injEq,true_and]
    omega

end BeeKEMVariants.Dynamic.D1Dirty
