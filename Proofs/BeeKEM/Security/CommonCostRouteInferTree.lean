module

public import Proofs.BeeKEM.Security.CommonCostRouteInfer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles

open Cost (Tick)
open Lottery.Script (TableCode)

abbrev Input (m n q : Nat) := Dispatch (Slot q) (TableCode m n q)

structure Annotated (m n q : Nat) where
  tree : Tree m q
  code : Leaves n tree
  pass : Bool

variable {P : Suite} {m n q : Nat}

def derive : Input m n q → Tick (Annotated m n q)
  | .emit T =>
    let roles := compute T
    let valid := inspect T roles.value
    ⟨⟨.emit roles.value,T,valid.value⟩,roles.steps + valid.steps + 5⟩
  | .same i j l r =>
    let a := derive l
    let b := derive r
    ⟨⟨.same i j a.value.tree b.value.tree,(a.value.code,b.value.code),
      a.value.pass && b.value.pass⟩,a.steps + b.steps + 7⟩

variable (p : Input m n q)

def shape := (derive p).value.tree

def attach : Leaves n (shape p) := (derive p).value.code

def accepts := (derive p).value.pass

theorem restore : programs (shape p) (attach p) = p := by
  unfold shape attach
  induction p with
  | emit => rfl
  | same _ _ _ _ l r => simp only [derive,programs,l,r]

theorem size_eq : (shape p).nodes = p.nodes := by
  simpa only [restore] using (size (shape p) (attach p)).symm

theorem accepts_eq : accepts p = check (shape p) (attach p) := by
  unfold shape attach accepts
  induction p with
  | emit => exact inspect_value _ _
  | same _ _ _ _ l r => simp only [derive,check,l,r]

theorem exists_of_check (t : Tree m q) (a : Leaves n t) (ok : check t a = true) :
    accepts (programs t a) = true := by
  induction t with
  | emit f =>
    change TableCode m n q at a
    have good := (valid_iff a).mpr ⟨f,ok⟩
    change (inspect a (compute a).value).value = true
    rw [inspect_value,compute_value]
    exact good
  | same _ _ _ _ l r =>
    rw [check,Bool.and_eq_true] at ok
    exact (Bool.and_eq_true ..).mpr ⟨l _ ok.1,r _ ok.2⟩

theorem accepts_iff :
    accepts p = true ↔ ∃ t : Tree m q, ∃ a : Leaves n t,
      programs t a = p ∧ check t a = true := by
  refine ⟨fun yes ↦ ⟨_,_,restore p,(accepts_eq p).symm.trans yes⟩,?_⟩
  rintro ⟨t,a,rfl,ok⟩
  exact exists_of_check t a ok

def approved (yes : accepts p = true) : Approved (shape p) n :=
  ⟨attach p,(accepts_eq p).symm.trans yes⟩

theorem apply_value (y : Tags P q) :
    Select.Meter.Actor.select (actor (shape p) (attach p) P) y =
      (Lottery.Script.code (Dispatch.value y p) (some y)).player (q+1) := by
  rw [actor_value, restore]

theorem least_at (t : Tree m q) (a : Leaves n t) (ok : check t a = true)
    (eq : programs t a = p) (y : Tags P q) (u : User m)
    (hit : (Dispatch.value y (shape p)).get u = true) :
    (Dispatch.value y t).get u = true := by
  subst p
  induction t with
  | emit =>
    change TableCode m n q at a
    change (compute a).value.get u = true at hit
    rw [compute_value] at hit
    exact least _ _ ok u hit
  | same i j l r hl hr =>
    rw [check,Bool.and_eq_true] at ok
    simp only [shape,programs,derive,Dispatch.value] at hit ⊢
    split at hit <;> split
    · exact hl _ ok.1 hit
    · contradiction
    · contradiction
    · exact hr _ ok.2 hit

def preprocessing (m q : Nat) := flagCost m q + Cost.scanBound (q+2) 12 + 7

theorem derive_steps : (derive p).steps ≤ p.nodes * preprocessing m q := by
  induction p with
  | emit T =>
    rw [Dispatch.nodes, one_mul]
    exact Nat.add_le_add (Nat.add_le_add (compute_steps T) (inspect_steps T _)) (by decide : 5 ≤ 7)
  | same _ _ _ _ l r =>
    rw [Dispatch.nodes,Nat.add_mul,Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.add_le_add l r) (Nat.le_add_left _ _)

theorem preprocessing_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ preprocessing (m z) (q z)) :=
  ((flag_poly pm pq).add (Cost.scan_poly (pq.add (PolyBound.const 2))
    (PolyBound.const 12))).add (PolyBound.const 7)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles
