module

public import Proofs.BeeKEMVariants.D1.Machine.DirtyLeft
public import Proofs.BeeKEMVariants.D1.Machine.DirtyRight

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Dirty

open D1Pool (Changes Delta row layout)
open HotRoster (Key)
open Std.DTreeMap.Internal

variable {M n a b c : ℕ}

variable {old t l r : T M} {k : Key M} {part localPart : Part M}

def finish (probes : ℕ) (child body : Part M) : Part M :=
  {body with made := child.made + body.made, reads := probes + child.reads + body.reads}

structure Built (old target : T M) (frames : ℕ) (o : Part M) : Prop where
  eq : o.tree = target
  log : Mark old target o.log (3*frames)
  made : o.made ≤ 3*frames
  reads : o.reads ≤ 15*frames

theorem Built.after {target : T M} {probes : ℕ}
    (prev : Built old t n part) (localOK : Rotation old target a localPart)
    (pay : probes ≤ 3) (bound : a ≤ 3*(n+1)) :
    Built old target (n+1) (finish probes part localPart) := by
  refine ⟨localOK.eq,localOK.log.grow bound,?_,?_⟩
  · have hi := prev.made
    have hj := localOK.made
    dsimp only [finish]
    omega
  · have hi := prev.reads
    have hj := localOK.reads
    dsimp only [finish]
    omega

structure Extremum (M : ℕ) where
  key : Key M
  value : Part M

def first (k : Key M) (l r : T M) : Extremum M :=
  match l with
  | .leaf => ⟨k,finish 1 nil (ref r .skip)⟩
  | .inner _ x _ u v =>
    let z := first x u v
    ⟨z.key,finish 1 z.value (turnR k z.value.tree r z.value.log .skip)⟩

def last (k : Key M) (l r : T M) : Extremum M :=
  match r with
  | .leaf => ⟨k,finish 1 nil (ref l .skip)⟩
  | .inner _ x _ u v =>
    let z := last x u v
    ⟨z.key,finish 1 z.value (turnL k l z.value.tree .skip z.value.log)⟩

theorem first_ok (hl : l.Balanced) (hr : r.Balanced)
    (ol : RosterTree.Old old l) (or : RosterTree.Old old r) (k : Key M) :
    (first k l r).key = (RosterTree.first k l r).1.k ∧
    Built old (RosterTree.first k l r).1.tree (RosterTree.first k l r).2 (first k l r).value := by
  induction l generalizing k r with
  | leaf =>
    exact ⟨rfl,rfl,.reuse or,Nat.zero_le _,show 1 ≤ 15 by decide⟩
  | inner n x w u v ih _ =>
    obtain ⟨ek,ok⟩ := ih hl.left hl.right ol.left ol.right x
    have step := turnR_ok (RosterTree.first_bal hl) hr ok.log (.reuse (c := 0) or) k
    simp only [first,RosterTree.first,ek,ok.eq]
    exact ⟨trivial,ok.after step (by decide) (by omega)⟩

theorem last_ok (hl : l.Balanced) (hr : r.Balanced)
    (ol : RosterTree.Old old l) (or : RosterTree.Old old r) (k : Key M) :
    (last k l r).key = (RosterTree.finalKey k l r).1.k ∧
    Built old (RosterTree.finalKey k l r).1.tree (RosterTree.finalKey k l r).2 (last k l r).value := by
  induction r generalizing k l with
  | leaf =>
    exact ⟨rfl,rfl,.reuse ol,Nat.zero_le _,show 1 ≤ 15 by decide⟩
  | inner n x w u v _ ih =>
    obtain ⟨ek,ok⟩ := ih hr.left hr.right or.left or.right x
    have step := turnL_ok hl (RosterTree.final_bal hr) (.reuse (c := 0) ol) ok.log k
    simp only [last,RosterTree.finalKey,ek,ok.eq]
    exact ⟨trivial,ok.after step (by decide) (by omega)⟩

def splice (l r : T M) : Part M :=
  match l,r with
  | .leaf,_ => finish 2 nil (ref r .skip)
  | .inner ..,.leaf => finish 3 nil (ref l .skip)
  | .inner m x _ a b,.inner n y _ c d =>
    if m < n then
      let z := first y c d
      finish 3 z.value (turnL z.key l z.value.tree .skip z.value.log)
    else
      let z := last x a b
      finish 3 z.value (turnR z.key z.value.tree r z.value.log .skip)

theorem splice_ok (hl : l.Balanced) (hr : r.Balanced)
    (ol : RosterTree.Old old l) (or : RosterTree.Old old r) :
    Built old (RosterTree.splice l r).1 ((RosterTree.splice l r).2+1) (splice l r) := by
  cases l with
  | leaf => exact ⟨rfl,.reuse or,Nat.zero_le _,show 2 ≤ 15 by decide⟩
  | inner m x v a b =>
    cases r with
    | leaf => exact ⟨rfl,.reuse ol,Nat.zero_le _,show 3 ≤ 15 by decide⟩
    | inner n y w c d =>
      simp only [splice,RosterTree.splice]
      split
      · obtain ⟨ek,ok⟩ := first_ok hr.left hr.right or.left or.right y
        have step := turnL_ok hl (RosterTree.first_bal hr) (.reuse (c := 0) ol) ok.log
          (RosterTree.first y c d).1.k
        rw [ek,ok.eq]
        exact ok.after step le_rfl (by omega)
      · obtain ⟨ek,ok⟩ := last_ok hl.left hl.right ol.left ol.right x
        have step := turnR_ok (RosterTree.final_bal hl) hr ok.log (.reuse (c := 0) or)
          (RosterTree.finalKey x a b).1.k
        rw [ek,ok.eq]
        exact ok.after step le_rfl (by omega)

end BeeKEMVariants.Dynamic.D1Dirty
