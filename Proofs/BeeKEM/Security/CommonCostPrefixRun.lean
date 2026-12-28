module

public import Proofs.BeeKEM.Security.CommonCostPrefixMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Cost (Tick)
open Adaptive.Meter (Reader)

structure Driver (P : Suite) (n m : Nat) (X σ : Type) where
  boot : Initial P m → Tick σ
  move : σ → Tick (X ⊕ Request (User m))
  resume : σ → Request (User m) → Response P n m → Tick σ
  finish : σ → Tick X

namespace Driver

variable {P : Suite} {n m q h : Nat} {X σ : Type} (C : Driver P n m X σ)

def expand : Nat → σ → Guide P n m X
  | 0, s => .done (C.finish s).value
  | d+1, s =>
    match (C.move s).value with
    | .inl i => .done i
    | .inr r => .ask r fun y ↦ expand d (C.resume s r y).value

def opening (fuel : Nat) : Opening P n m X := fun a ↦ C.expand fuel (C.boot a).value

inductive Reached : Nat → σ → Prop
  | start (a : Initial P m) : Reached 0 (C.boot a).value
  | after {i : Nat} {z : σ} {r : Request (User m)} (past : Reached i z)
      (asked : (C.move z).value = .inr r) (y : Response P n m) :
      Reached (i+1) (C.resume z r y).value

structure Within (fuel u : Nat) : Prop where
  boot : ∀ a, (C.boot a).steps ≤ u
  move : ∀ i z, C.Reached i z → i < fuel → (C.move z).steps ≤ u
  resume : ∀ i z, C.Reached i z → i < fuel → ∀ r, (C.move z).value = .inr r →
    ∀ y, (C.resume z r y).steps ≤ u
  finish : ∀ z, C.Reached fuel z → (C.finish z).steps ≤ u

variable {w : Inputs P m q h} (R : Reader w) (mark : User m → Bool) (hh : 0 < h)
    (fill : P.SK) (g : MapKey P n) (k : Nat)

def drive : Nat → Public.State (User m) P → σ → Tick (Option X × List (Field m q))
  | 0, _, z =>
    let f := C.finish z
    ⟨(some f.value,[]),f.steps+3⟩
  | d+1, s, z =>
    let move := C.move z
    match move.value with
    | .inl i => ⟨(some i,[]),move.steps+4⟩
    | .inr r =>
      let a := request R mark hh fill g k s r
      match a.value.1 with
      | none => ⟨(none,a.value.2),move.steps+a.steps+6⟩
      | some y =>
        let next := C.resume z r y.2
        let t := drive d y.1 next.value
        ⟨(t.value.1,a.value.2 ++ t.value.2),
          move.steps+a.steps+next.steps+2*a.value.2.length+t.steps+10⟩

theorem drive_value (d : Nat) (s : Public.State (User m) P) (z : σ) :
    (C.drive R mark hh fill g k d s z).value =
      (simulate mark hh fill g k s (C.expand d z)).eval w := by
  induction d generalizing s z with
  | zero => rfl
  | succ d ih =>
    simp only [drive,expand]
    cases eq : (C.move z).value with
    | inl i => rfl
    | inr r =>
      rw [simulate_ask R]
      dsimp only
      cases (request R mark hh fill g k s r).value.1 <;> simp only [ih]

theorem drive_length (d : Nat) (s : Public.State (User m) P) (z : σ) :
    (C.drive R mark hh fill g k d s z).value.2.length ≤ d*countReads m q := by
  induction d generalizing s z with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    simp only [drive,Nat.succ_mul d, Nat.add_comm (d*countReads m q)]
    cases (C.move z).value with
    | inl => exact Nat.zero_le _
    | inr r =>
      dsimp only
      have seen := request_length R mark hh fill g k s r
      cases (request R mark hh fill g k s r).value.1 with
      | none => exact seen.trans (Nat.le_add_right _ _)
      | some y =>
        simp only [List.length_append]
        exact Nat.add_le_add seen (ih _ _)

def run : Tick (Option X × List (Field m q)) :=
  let a := load R mark 0
  let z := C.boot (fun u ↦ (a.value.1.start u).1)
  let t := C.drive R mark hh fill g k (q+1) (none,∅) z.value
  ⟨(t.value.1,a.value.2 ++ t.value.2),
    a.steps+z.steps+2*a.value.2.length+t.steps+10⟩

theorem run_value :
    (C.run R mark hh fill g k).value =
      (decideTree mark hh fill g k (C.opening (q+1))).eval w := by
  simp only [run,drive_value,load_value,decideTree,Decision.eval_chain,Decision.value,opening]

def logBound (m q : Nat) := (q+2)*countReads m q

theorem run_length :
    (C.run R mark hh fill g k).value.2.length ≤ logBound m q := by
  simp only [run,List.length_append,logBound,Nat.succ_mul q.succ, Nat.add_comm ((q+1)*_)]
  exact Nat.add_le_add (load_length R mark 0) (C.drive_length _ _ _ _ _ _ _ _ _)

theorem log_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ logBound (m z) (q z)) :=
  (pq.add (PolyBound.const 2)).mul (count_poly pm pq)

end Driver

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
