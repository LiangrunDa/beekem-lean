module

public import Proofs.BeeKEM.Security.PhaseTrafficLong

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

variable {m q k e : Nat} {x : User m} {s : View} {i : Wide.Slot q}
    {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {X : Mask m q} {use : Common.Access m}

open Cost (Tick ViewBound)
open Cost.Path (table table_steps table_value)
open Select.Meter.Log (fillBound fill_poly)
open Learning.BatchFit.Prune

def scan (x : User m) : List (Query (User m)) → Tick Nat
  | [] => ⟨0,1⟩
  | r :: tail =>
    let z := scan x tail
    match r with
    | .compromise u v =>
      if x = u then ⟨max (v.sup id + 1) z.value,z.steps+4*v.card+8⟩
      else ⟨z.value,z.steps+4⟩
    | _ => ⟨z.value,z.steps+3⟩

theorem scan_le : (scan x qs).value ≤ e ↔
    ∀ v, Query.compromise x v ∈ qs → v.sup id < e := by
  induction qs with
  | nil => simp [scan]
  | cons a tail ih =>
    cases a with
    | compromise u v =>
      by_cases same : x = u
      · subst u
        simp only [scan,ite_true,max_le_iff,Nat.succ_le_iff,ih,List.mem_cons,Query.compromise.injEq]
        grind
      · simp [scan,same,ih]
    | _ => simp [scan,ih]

theorem scan_value : (scan x qs).value = limit qs x :=
  le_antisymm (scan_le.mpr (limit_le.mp le_rfl)) (limit_le.mpr (scan_le.mp le_rfl))

theorem scan_steps (views : ViewBound qs (q+1)) :
    (scan x qs).steps ≤ qs.length * (4*(q+1)+8) + 1 := by
  induction qs with
  | nil => simp [scan]
  | cons r tail ih =>
    have old := ih fun a v mem ↦ views a v (List.mem_cons_of_mem _ mem)
    rw [List.length_cons,Nat.succ_mul]
    cases r with
    | compromise u v =>
      have cap := views u v List.mem_cons_self
      rw [scan]
      split <;> dsimp only <;> omega
    | _ => simp only [scan]; omega

def digit (q : Nat) (qs : List (Query (User m))) (x : User m) : Tick (Fin (q+3)) :=
  let z := scan x qs
  ⟨⟨min z.value (q+2),by omega⟩,z.steps+4⟩

def size (m q : Nat) := (q+3)^(m+1)

def number (q : Nat) (t : Transcript (User m)) : Fin (size m q) :=
  finFunctionFinEquiv (snapshot q t.log)

def numberCode (q : Nat) (t : Transcript (User m)) : Tick (Fin (size m q)) :=
  let a := table (digit q t.log)
  ⟨finFunctionFinEquiv a.value,a.steps + 10*(m+1)+3⟩

theorem number_value : (numberCode q t).value = number q t := by
  simp only [numberCode,number,table_value,digit,scan_value]
  rfl

def price (m q : Nat) :=
  fillBound (m+1) ((q+1)*(4*(q+1)+8)+1+4) + 10*(m+1)+3

theorem number_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (numberCode q t).steps ≤ price m q := by
  refine Nat.add_le_add_right (Nat.add_le_add_right (table_steps ?_) _) _
  exact fun v ↦ Nat.add_le_add_right ((scan_steps (x := v) views).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) 1)) 4

def rule (m q : Nat) : Shard.Rule m q (size m q) (m+2) :=
  ⟨Nat.pow_pos (Nat.succ_pos _),Feature.author m q,number q⟩

def code (m q : Nat) : Shard.Meter.Program (rule m q) :=
  ⟨Feature.authorProgram m q,numberCode q,fun _ ↦ number_value⟩

theorem price_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ price (m z) (q z)) :=
  let u := pm.add (PolyBound.const 1)
  let v := pq.add (PolyBound.const 1)
  let c := v.mul (((PolyBound.const 4).mul v).add (PolyBound.const 8))
  ((fill_poly u ((c.add (PolyBound.const 1)).add (PolyBound.const 4))).add
    ((PolyBound.const 10).mul u)).add (PolyBound.const 3)

theorem size_poly {q : Nat → Nat} (m : Nat) (pq : PolyBound q) :
    PolyBound (fun z ↦ size m (q z)) :=
  Learning.BatchFit.Many.Meter.pow_poly (pq.add (PolyBound.const 3)) (m+1)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
