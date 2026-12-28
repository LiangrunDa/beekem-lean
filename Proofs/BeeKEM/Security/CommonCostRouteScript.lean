module

public import Proofs.BeeKEM.Security.CommonCostRouteTableEndpoint
public import Proofs.BeeKEM.Security.CommonCostScript
import Batteries.Data.Vector.Lemmas

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles

open Cost (Tick)
open Lottery.Script (Flags TableCode)
open Select.Meter.Actor (select)

abbrev Tree (m q : Nat) := Dispatch (Slot q) (Flags m)

variable {P : Suite} {m n q s k : Nat}

def Leaves (n : Nat) : Tree m q → Type
  | .emit _ => TableCode m n q
  | .same _ _ left right => Leaves n left × Leaves n right

def programs : (t : Tree m q) → Leaves n t → Dispatch (Slot q) (TableCode m n q)
  | .emit _, a => .emit a
  | .same i j left right, a => .same i j (programs left a.1) (programs right a.2)

def check : (t : Tree m q) → Leaves n t → Bool
  | .emit f, a => Lottery.Script.valid a f
  | .same _ _ left right, a => check left a.1 && check right a.2

def inspect (T : TableCode m n q) (f : Flags m) : Tick Bool :=
  Cost.every (List.finRange (q+2)) fun pc ↦
    ⟨Lottery.Script.permits f (T.get pc).yes.command &&
      Lottery.Script.permits f (T.get pc).no.command,12⟩

theorem inspect_value (T : TableCode m n q) (f : Flags m) :
    (inspect T f).value = Lottery.Script.valid T f := by
  apply Bool.eq_iff_iff.mpr
  simp only [inspect,Cost.every_true,Lottery.Script.valid,List.all_eq_true]

theorem inspect_steps (T : TableCode m n q) (f : Flags m) :
    (inspect T f).steps ≤ Cost.scanBound (q+2) 12 :=
  Cost.every_steps List.length_finRange.le (fun _ _ ↦ le_rfl)

def audit : (t : Tree m q) → Leaves n t → Tick Bool
  | .emit f, a => inspect a f
  | .same _ _ l r, a => (audit l a.1).both (audit r a.2)

theorem audit_value (t : Tree m q) (a : Leaves n t) : (audit t a).value = check t a := by
  induction t with
  | emit => exact inspect_value _ _
  | same _ _ _ _ l r => simp only [audit,Tick.both,check,l,r]

theorem audit_steps (t : Tree m q) (a : Leaves n t) :
    (audit t a).steps ≤ t.nodes * Cost.scanBound (q+2) 12 := by
  induction t with
  | emit =>
    rw [Dispatch.nodes,one_mul]
    exact inspect_steps _ _
  | same _ _ _ _ l r =>
    simp only [audit, Tick.both, Dispatch.nodes, Nat.add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add (l _) (r _)) (Nat.le_add_left 1 _)

theorem audit_poly {q s : Nat → Nat} (pq : PolyBound q) (ps : PolyBound s) :
    PolyBound (fun z ↦ s z * Cost.scanBound (q z+2) 12) :=
  ps.mul (Cost.scan_poly (pq.add (PolyBound.const 2)) (PolyBound.const 12))

theorem size (t : Tree m q) (a : Leaves n t) : (programs t a).nodes = t.nodes := by
  induction t with
  | emit => rfl
  | same _ _ _ _ l r => simp only [programs,Dispatch.nodes,l,r]

theorem valid_at (t : Tree m q) (a : Leaves n t) (ok : check t a = true) (y : Tags P q) :
    Lottery.Script.valid (Dispatch.value y (programs t a)) (Dispatch.value y t) = true := by
  induction t with
  | emit => exact ok
  | same i j _ _ l r =>
    rw [check,Bool.and_eq_true] at ok
    simp only [programs,Dispatch.value]
    split
    · exact l _ ok.1
    · exact r _ ok.2

def project (u : User m) : Tree m q → Choice (Slot q)
  | .emit f => .emit (f.get u)
  | .same i j left right => .same i j (project u left) (project u right)

theorem project_size (u : User m) (t : Tree m q) : (project u t).nodes = t.nodes := by
  induction t with
  | emit => rfl
  | same _ _ _ _ l r => simp only [project,Dispatch.nodes,Choice.nodes,l,r]

theorem project_value (u : User m) (t : Tree m q) (y : Tags P q) :
    Choice.value y (project u t) = (Dispatch.value y t).get u := by
  induction t with
  | emit => rfl
  | same _ _ _ _ l r =>
    simp only [project,Choice.value,Dispatch.value]
    split <;> assumption

variable (t : Tree m q) (a : Leaves n t)

def actor (P : Suite) : Select.Meter.Actor.Tagged P m n q (Lottery.Script.State P m n q) :=
  fun y ↦
    let selected := Dispatch.step y (programs t a)
    ⟨Lottery.Script.code selected.value (some y),selected.steps+3⟩

theorem actor_value (y : Tags P q) :
    select (actor t a P) y =
      (Lottery.Script.code (Dispatch.value y (programs t a)) (some y)).player (q+1) := by
  simp only [select,actor,Dispatch.step_value]

def bill (q s : Nat) := 6*s+3+Lottery.Script.bound q

theorem actor_fits (P : Suite) (small : t.nodes ≤ s) :
    Select.Meter.Actor.Fits (actor t a P) (bill q s) := by
  intro y
  have pay := Dispatch.within y ((size t a).le.trans small)
  have run := Lottery.Script.within (Dispatch.step y (programs t a)).value (some y)
  have tail := Nat.le_add_left (Lottery.Script.bound q) (6*s+3)
  exact ⟨(Nat.add_le_add_right pay 3).trans (Nat.le_add_right _ _),
    ⟨fun u ↦ (run.boot u).trans tail,
      fun d x past le ↦ (run.move d x past le).trans tail,
      fun d x req past lt eq u ↦ (run.resume d x req past lt eq u).trans tail⟩⟩

theorem bill_poly {q s : Nat → Nat} (pq : PolyBound q) (ps : PolyBound s) :
    PolyBound (fun z ↦ bill (q z) (s z)) :=
  (((PolyBound.const 6).mul ps).add (PolyBound.const 3)).add (Lottery.Script.bound_poly pq)

def table (small : t.nodes ≤ s) : HeaderTable m q 1 (s+1) where
  marks := Vector.ofFn fun _ ↦ Vector.ofFn fun u ↦
    ⟨project u t, (project_size u t).le.trans (Nat.le_succ_of_le small)⟩
  rows := Vector.ofFn fun _ ↦ Vector.ofFn fun _ ↦ ⟨.emit true,Nat.succ_le_succ (Nat.zero_le s)⟩
  fallback := 0

theorem table_eq (small : t.nodes ≤ s) (x : Both P m q) :
    ((table t small).menu x).mask 0 = (Compile.Fixed.menu (Dispatch.value x.1 t) q).mask 0 := by
  have marks : (((table t small).menu x).mask 0).initial = (Dispatch.value x.1 t).get := by
    funext u
    simp only [HeaderTable.menu, HeaderTable.mark, BitsCode.read, table, Vector.get_ofFn,
      project_value]
  have rows : (((table t small).menu x).mask 0).row =
      ((Compile.Fixed.menu (Dispatch.value x.1 t) q).mask 0).row := by
    funext j
    rw [Compile.Fixed.row]
    simp only [HeaderTable.menu,BitsCode.read,table,Vector.get_ofFn,Choice.value]
  exact congrArg₂ Mask.mk marks rows

theorem covered (small : t.nodes ≤ s) (x : Both P m q) (tr : Transcript (User m))
    (ok : Lottery.Script.Respects (Dispatch.value x.1 t) tr) :
    ((table t small).menu x).chosen k (all m) tr = true := by
  refine (Menu.chosen_iff ..).mpr ⟨0,?_⟩
  rw [table_eq]
  exact ⟨fun j _ ↦ Compile.Fixed.row _ j, ok.rostered _, ok.wallet k _⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles
