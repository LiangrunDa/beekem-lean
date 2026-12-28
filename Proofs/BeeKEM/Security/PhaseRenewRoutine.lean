module

public import Proofs.BeeKEM.Security.PhaseRenewRows
public import Proofs.BeeKEM.Security.CommonPackCostSlice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

open Cost (Tick)
open Common.Pack.Meter (Routine)

structure Table (m q : Nat) where
  cut : Fin (q+2)
  slots : Vector (Option (Fin (q+2))) (m+1)

namespace Table

def policy (T : Table m q) : Policy m :=
  ⟨T.cut.val,fun x ↦ (T.slots.get x).map Fin.val⟩

def count (x : User m) (d : Nat) : Nat → List (Query (User m)) → Tick Nat
  | n, [] => ⟨n,1⟩
  | n, y :: ys =>
    let c := count x d (consume x d n y) ys
    ⟨c.value,c.steps + 9⟩

theorem count_value (n : Nat) : (count x d n qs).value = left x d n qs := by
  induction qs generalizing n with
  | nil => rfl
  | cons y ys ih => exact ih _

theorem count_steps (n : Nat) : (count x d n qs).steps = 9 * qs.length + 1 := by
  induction qs generalizing n with
  | nil => rfl
  | cons y ys ih =>
    simp only [count,List.length_cons,ih]
    omega

def separate : List (Query (User m)) → Tick (List (Query (User m)) × Option (Query (User m)))
  | [] => ⟨([],none),1⟩
  | [r] => ⟨([],some r),4⟩
  | r :: s :: qs =>
    let z := separate (s :: qs)
    ⟨(r :: z.value.1,z.value.2),z.steps+4⟩

theorem separate_value : (separate qs).value = (qs.dropLast,qs.getLast?) := by
  induction qs with
  | nil => rfl
  | cons r qs ih =>
    cases qs with
    | nil => rfl
    | cons s qs =>
      simp only [separate,ih]
      rfl

theorem separate_steps : (separate qs).steps ≤ 4 * qs.length + 1 := by
  induction qs with
  | nil => exact le_rfl
  | cons r qs ih =>
    cases qs with
    | nil => exact (show 4 ≤ 4 * 1 + 1 from by decide)
    | cons s qs =>
      simp only [separate,List.length_cons]
      simp only [List.length_cons] at ih
      omega

variable (T : Table m q)

def scan (i : Wide.Slot q) (ys : List (Query (User m))) : Tick Bool :=
  if i.val+1 ≤ T.cut.val then ⟨true,4⟩ else
    let info := separate ys
    let base := info.steps+10
    match info.value.2 with
    | some (.update x _) =>
      match T.slots.get x with
      | none => ⟨true,base⟩
      | some v =>
        let c := count x v.val 0 info.value.1
        ⟨decide (0 < c.value),base+c.steps⟩
    | _ => ⟨false,base⟩

theorem scan_value (i : Wide.Slot q) :
    (T.scan i qs).value = read T.policy i qs := by
  simp only [scan,policy,read,separate_value]
  by_cases early : i.val+1 ≤ T.cut.val
  · erw [ite_eq_left early,ite_eq_left early]
  erw [ite_eq_right early,ite_eq_right early]
  cases qs.getLast? with
  | none => rfl
  | some z =>
    cases z with
    | update x e => cases h : T.slots.get x <;> simp [h,count_value]
    | _ => rfl

def price (q : Nat) := 13*(q+1)+12

theorem scan_steps (i : Wide.Slot q) (len : qs.length ≤ q+1) :
    (T.scan i qs).steps ≤ price q := by
  have sep := separate_steps (qs := qs)
  have short : qs.dropLast.length ≤ q+1 := by simp only [List.length_dropLast]; omega
  simp only [scan,separate_value,price]
  split
  · dsimp only
    omega
  split
  · split <;> simp only [count_steps] <;> omega
  dsimp only
  omega

def routine : Routine (program T.policy q) where
  initial _ _ := ⟨true,1⟩
  read _ := T.scan
  initial_value _ _ := rfl
  read_value _ i _ := T.scan_value i

theorem within : T.routine.Within (price q) :=
  ⟨fun _ _ ↦ (by dsimp [routine,price]; omega),fun _ i _ len _ ↦ T.scan_steps i len⟩

theorem price_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ price (q z)) :=
  ((PolyBound.const 13).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 12)

end Table

end Renew
end Proofs.BeeKEM.Security.Live.Phase
