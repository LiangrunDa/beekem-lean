module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveRead
public import Proofs.BeeKEM.Security.CommonPrefixStock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter

open Cost (Tick)
open Cost.Path (table_value table_steps)
open Adaptive.Meter (Reader readCost read_poly)
open Select.Meter.Log (fillBound fill_poly)

variable {P : Suite} {m q h r : Nat} {X : Type}
    {w : Inputs P m q h} (R : Reader w) (mark : User m → Bool) (d : Nat)

def admission (u : User m) : Tick (Entry P × List (Field m q)) :=
  if mark u then
    let key := R.get (.registered u)
    ⟨((key.value,none),[.registered u]),key.steps+7⟩
  else
    let key := R.get (.localKey u)
    ⟨((key.value.1,some key.value.2),[.localKey u]),key.steps+8⟩

def spareRow (i : Slot q) : Tick ((Fin h → P.PK) × List (Field m q)) :=
  let key := R.get (.dummy i)
  ⟨(key.value,[.dummy i]),key.steps+3⟩

def earlier (i : Slot q) : Tick (Option (Epoch P m q h) × List (Field m q)) :=
  if i.val < d then
    let keys := R.get (.epoch i)
    ⟨(some keys.value,[.epoch i]),keys.steps+5⟩
  else ⟨(none,[]),3⟩

theorem admission_value (u : User m) :
    (admission R mark u).value = (first mark u).eval w := by
  cases eq : mark u <;>
    simp only [admission,first,eq,↓reduceIte,Decision.eval,R.correct]
  rfl

theorem spareRow_value (i : Slot q) : (spareRow R i).value = (extra i).eval w := by
  simp only [spareRow,extra,Decision.eval,R.correct]

theorem earlier_value (i : Slot q) : (earlier R d i).value = (before d i).eval w := by
  by_cases eq : i.val < d <;>
    simp only [earlier,before,eq,↓reduceIte,Decision.eval,R.correct]

def logs (a : Fin r → X × List (Field m q)) :=
  (List.ofFn fun i ↦ (a i).2).flatten

theorem gather_logs (w : Inputs P m q h) (a : Fin r → Decision P m q h X) :
    ((Decision.gather a).eval w).2 = logs (fun i ↦ (a i).eval w) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Decision.gather,Decision.eval_chain,Decision.eval_chain]
    dsimp only
    rw [ih]
    simp only [Decision.eval,List.append_nil,logs,List.ofFn_succ,List.flatten_cons]

theorem length_logs (a : Fin r → X × List (Field m q))
    (short : ∀ i, (a i).2.length ≤ 1) : (logs a).length ≤ r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    have head := short 0
    have tail := ih (fun i ↦ a i.succ) (fun i ↦ short i.succ)
    simp only [logs,List.ofFn_succ,List.flatten_cons,List.length_append] at tail ⊢
    omega

def countReads (m q : Nat) := (m+1) + ((q+1) + (q+1))

def load : Tick (Stock P m q h × List (Field m q)) :=
  let users := Cost.Path.table (admission R mark)
  let dummy := Cost.Path.table (spareRow R)
  let rows := Cost.Path.table (earlier R d)
  let data : Stock P m q h :=
    ⟨fun u ↦ (users.value u).1,fun i ↦ (dummy.value i).1,fun i ↦ (rows.value i).1⟩
  let log := logs users.value ++ (logs dummy.value ++ logs rows.value)
  ⟨(data,log),users.steps + dummy.steps + rows.steps + 6 * countReads m q + 8⟩

theorem load_value : (load R mark d).value = (Prefix.collect mark d).eval w := by
  apply Prod.ext
  · change _ = (Prefix.collect mark d).value w
    simp only [load,table_value,admission_value,spareRow_value,earlier_value,Prefix.collect,
      Decision.value_chain,Decision.value_gather]
    rfl
  · simp only [load,table_value,admission_value,spareRow_value,earlier_value,Prefix.collect,
      Decision.eval_chain,gather_logs,Decision.eval,List.append_nil]

theorem load_length : (load R mark d).value.2.length ≤ countReads m q := by
  simp only [load,table_value,List.length_append,countReads]
  apply Nat.add_le_add
  · apply length_logs
    intro u
    simp only [admission]
    split <;> exact le_rfl
  · apply Nat.add_le_add
    · exact length_logs _ fun _ ↦ le_rfl
    · apply length_logs
      intro i
      simp only [earlier]
      split
      · exact le_rfl
      · exact Nat.zero_le 1

def price (m q h : Nat) :=
  fillBound (m+1) (readCost h + 8) + fillBound (q+1) (readCost h + 3) +
    fillBound (q+1) (readCost h + 5) + 6 * countReads m q + 8

theorem load_steps (cheap : R.Within) : (load R mark d).steps ≤ price m q h := by
  simp only [load,price]
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (table_steps ?_) (table_steps ?_)) (table_steps ?_)) _) _
  · intro u
    simp only [admission]
    split
    · exact Nat.add_le_add (cheap _) (by decide : 7 ≤ 8)
    · exact Nat.add_le_add_right (cheap _) 8
  · exact fun _ ↦ Nat.add_le_add_right (cheap _) 3
  · intro i
    simp only [earlier]
    split
    · exact Nat.add_le_add_right (cheap _) 5
    · exact Nat.le_trans (by decide : 3 ≤ 5) (Nat.le_add_left _ _)

theorem count_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ countReads (m z) (q z)) :=
  let n := pq.add (PolyBound.const 1)
  (pm.add (PolyBound.const 1)).add (n.add n)

theorem price_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ price (m z) (q z) (h z)) :=
  let n := pq.add (PolyBound.const 1)
  let read := read_poly ph
  let users := fill_poly (pm.add (PolyBound.const 1)) (read.add (PolyBound.const 8))
  let dummy := fill_poly n (read.add (PolyBound.const 3))
  let rows := fill_poly n (read.add (PolyBound.const 5))
  (((users.add dummy).add rows).add ((PolyBound.const 6).mul
    (count_poly pm pq))).add (PolyBound.const 8)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Meter
