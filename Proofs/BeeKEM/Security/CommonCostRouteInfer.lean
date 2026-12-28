module

public import Proofs.BeeKEM.Security.CommonCostRouteScriptFamily
import Batteries.Data.Vector.Lemmas

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles

open Cost (Tick)
open Lottery.Script (Flags TableCode Command)
open Select.Meter.Log (fillBound fill_poly)

variable {m n q : Nat}

def needs (u : User m) : Command m q → Bool
  | .create a | .add _ a | .update a => decide (a = u)
  | _ => false

def accessed (T : TableCode m n q) (u : User m) (pc : Fin (q+2)) : Bool :=
  needs u (T.get pc).yes.command || needs u (T.get pc).no.command

def inferFlags (T : TableCode m n q) : Flags m :=
  Vector.ofFn fun u ↦ (List.finRange (q+2)).any (accessed T u)

theorem get_iff (T : TableCode m n q) (u : User m) :
    (inferFlags T).get u = true ↔ ∃ pc : Fin (q+2),
      needs u (T.get pc).yes.command = true ∨ needs u (T.get pc).no.command = true := by
  simp only [inferFlags,Vector.get_ofFn,List.any_eq_true,List.mem_finRange,true_and,
    accessed,Bool.or_eq_true]

theorem requires (f : Flags m) (c : Command m q) (u : User m)
    (allow : Lottery.Script.permits f c = true) (hit : needs u c = true) : f.get u = true := by
  cases c <;> simp_all [needs,Lottery.Script.permits]

theorem least (T : TableCode m n q) (f : Flags m) (ok : Lottery.Script.valid T f = true)
    (u : User m) (seen : (inferFlags T).get u = true) : f.get u = true := by
  simp only [Lottery.Script.valid,List.all_eq_true,List.mem_finRange,
    forall_true_left,Bool.and_eq_true] at ok
  obtain ⟨pc,hit | hit⟩ := (get_iff T u).mp seen
  · exact requires f _ u (ok pc).1 hit
  · exact requires f _ u (ok pc).2 hit

theorem permits_least (T : TableCode m n q) (f : Flags m)
    (ok : Lottery.Script.valid T f = true) (c : Command m q)
    (here : ∀ u, needs u c = true → (inferFlags T).get u = true)
    (allowed : Lottery.Script.permits f c = true) :
    Lottery.Script.permits (inferFlags T) c = true := by
  cases c with
  | create a | add _ a | update a => exact here a (by simp [needs])
  | compromise u =>
    simp only [Lottery.Script.permits,Bool.not_eq_true',Bool.eq_false_iff,Ne] at allowed ⊢
    exact fun hit ↦ allowed (least T f ok u hit)
  | _ => rfl

theorem valid_iff (T : TableCode m n q) :
    Lottery.Script.valid T (inferFlags T) = true ↔ ∃ f, Lottery.Script.valid T f = true := by
  refine ⟨fun ok ↦ ⟨_,ok⟩,?_⟩
  rintro ⟨f,ok⟩
  have each := ok
  simp only [Lottery.Script.valid,List.all_eq_true,List.mem_finRange,forall_true_left,
    Bool.and_eq_true] at each ⊢
  intro pc
  exact ⟨permits_least T f ok _ (fun u hit ↦ (get_iff T u).mpr ⟨pc,.inl hit⟩) (each pc).1,
    permits_least T f ok _ (fun u hit ↦ (get_iff T u).mpr ⟨pc,.inr hit⟩) (each pc).2⟩

def scan (T : TableCode m n q) (u : User m) : Tick Bool :=
  Cost.someOf (List.finRange (q+2)) fun pc ↦ ⟨accessed T u pc,10⟩

theorem scan_value (T : TableCode m n q) (u : User m) :
    (scan T u).value = (List.finRange (q+2)).any (accessed T u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [scan, Cost.someOf_true,List.any_eq_true]

def compute (T : TableCode m n q) : Tick (Flags m) :=
  let cache := Cost.Path.table (scan T)
  ⟨Vector.ofFn cache.value,cache.steps+(m+1)*2+1⟩

theorem compute_value (T : TableCode m n q) : (compute T).value = inferFlags T := by
  simp only [compute,Cost.Path.table_value,scan_value,inferFlags]

def flagCost (m q : Nat) := fillBound (m+1) (Cost.scanBound (q+2) 10) + (m+1)*2 + 1

theorem compute_steps (T : TableCode m n q) : (compute T).steps ≤ flagCost m q := by
  refine Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _
  exact Cost.Path.table_steps fun _ ↦
    Cost.someOf_steps List.length_finRange.le (fun _ _ ↦ le_rfl)

theorem flag_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ flagCost (m z) (q z)) :=
  ((fill_poly (pm.add (PolyBound.const 1))
    (Cost.scan_poly (pq.add (PolyBound.const 2)) (PolyBound.const 10))).add
    ((pm.add (PolyBound.const 1)).mul (PolyBound.const 2))).add (PolyBound.const 1)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles
