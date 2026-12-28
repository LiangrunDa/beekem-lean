module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireSupply

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

structure Book (M : ℕ) where
  values : D1Paid.Bits (Fin M)
  items : ℕ
  pointers : ℕ
  marks : ℕ

def step (clear : Name (Fin M) → Bool) (s : Book M) (p : D1Wire.Meta.Item M) : Book M :=
  let readings := p.refs.map s.values
  let ok := D1Paid.self clear p.id && readings.all id
  ⟨Function.update s.values p.id ok,s.items+1,s.pointers+readings.length,
    s.marks+(message p).toList.length⟩

def pointers (xs : List (D1Wire.Meta.Item M)) :=
  (xs.map fun p ↦ p.refs.length).sum

def run (clear : Name (Fin M) → Bool) (xs : List (D1Wire.Meta.Item M)) :=
  xs.foldl (step clear) ⟨fun _ ↦ false,0,0,0⟩

theorem value (clear : Name (Fin M) → Bool) (s : Book M) (p : D1Wire.Meta.Item M) :
    (step clear s p).values = D1Paid.put clear s.values p := by
  simp [step,D1Paid.put,List.all_map]

theorem replay_cost (clear : Name (Fin M) → Bool) (s : Book M) (xs : List (D1Wire.Meta.Item M)) :
    let out := xs.foldl (step clear) s
    out.values = xs.foldl (D1Paid.put clear) s.values ∧
    out.items = s.items + xs.length ∧ out.pointers = s.pointers + pointers xs ∧
    out.marks = s.marks + (visible xs).length := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons h xs ih =>
    obtain ⟨v,n,p,m⟩ := ih (step clear s h)
    dsimp only at v n p m ⊢
    refine ⟨?_,?_,?_,?_⟩
    · rw [List.foldl_cons,v,value,List.foldl_cons]
    · rw [List.foldl_cons,n]
      simp [step, Nat.add_assoc,Nat.add_comm 1]
    · rw [List.foldl_cons,p]
      simp [step,pointers,Nat.add_assoc]
    · rw [List.foldl_cons,m]
      cases h <;> simp [step,visible,Head.LocalName.message,List.filterMap_cons,Nat.add_assoc,Nat.add_comm 1]

theorem run_cost (clear : Name (Fin M) → Bool) (xs : List (D1Wire.Meta.Item M)) :
    let out := run clear xs
    out.values = D1Paid.bits clear xs ∧ out.items = xs.length ∧
    out.pointers = pointers xs ∧ out.marks = (visible xs).length := by
  simpa only [run,D1Paid.bits,Nat.zero_add] using
    replay_cost clear ⟨fun _ ↦ false,0,0,0⟩ xs

def prepared (n : ℕ) (x : Fin M) (xs : List (D1Wire.Meta.Item M)) :=
  let st := (tr.base n).state
  run (D1Paid.clear (D1Paid.received st x) (D1Paid.localRecords st x xs)) xs

variable {xs : List (D1Wire.Meta.Item M)} {db : Cache (Fin M)}

theorem preparation (sup : Supply tr n b e xs db) (x : Fin M) :
    let book := prepared tr n x xs
    book.values = settledBits (tr.base n).state x xs ∧ book.items = xs.length ∧
    book.pointers = pointers xs ∧
    book.marks = ((tr.base n).state.hist.dag.past (tr.idx b).state.hist.rank).card := by
  rw [← loaded tr sup]
  exact run_cost _ _

theorem use_prepared (sup : Supply tr n b e xs db) (x : Fin M) :
    collect (D1Wire.Meta.causal tr b e) (D1Paid.done (D1Paid.received (tr.base n).state x))
      (decide ((remaining tr n b e x).card = 0))
      (join db (prepared tr n x xs).values) = cells tr n b e x xs db := by
  rw [(preparation tr sup x).1]
  rfl

end Proofs.BeeKEM.Variants.C1.HotWire
