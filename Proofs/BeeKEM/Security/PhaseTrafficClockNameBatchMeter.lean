module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatchRound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

open Cost (someOf someOf_true someOf_steps scanBound scan_poly)
open Pack.Meter (Slicer)
open Polar.Stagger (author)
section One
variable {m q p : Nat} {F : Feature m q 2} {V : Feature.Program F}
    {xs : List (Query (User m))}

def matchesUpdate (x : User m) (e : Nat) : Query (User m) → Bool
  | .update y d => decide (y = x ∧ d = e)
  | _ => false

theorem matches_iff (x : User m) (e : Nat) (a : Query (User m)) :
    matchesUpdate x e a = true ↔ a = .update x e := by
  cases a <;> simp [matchesUpdate]

def check (V : Feature.Program F) (i : Wide.Slot q) (xs : List (Query (User m)))
    (x : User m) (j : Wide.Slot q) : Tick Bool :=
  let present := someOf xs fun a ↦ ⟨matchesUpdate x (j.val+1) a,5⟩
  let old := Slicer.through.take j xs
  let b := V.run j old.value
  ⟨decide (j < i) && present.value && decide (b.value = 1),
    present.steps + old.steps + b.steps + 6⟩

theorem check_true (V : Feature.Program F) (i : Wide.Slot q)
    (xs : List (Query (User m))) (x : User m) (j : Wide.Slot q) :
    (check V i xs x j).value = true ↔ j ∈ done F xs x i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,someOf_true,Slicer.through.value,
    V.value,done_iff,matches_iff,exists_eq_right,and_assoc]

def fee (q p : Nat) := scanBound (q+1) 5 + Slicer.price q + p + 6

theorem check_steps (ok : V.Within p) (i : Wide.Slot q) (x : User m) (j : Wide.Slot q)
    (short : xs.length ≤ q+1) (views : ViewBound xs (q+1)) :
    (check V i xs x j).steps ≤ fee q p := by
  have part := Slicer.through.limits j xs short views
  apply Nat.add_le_add_right _ 6
  apply Nat.add_le_add _ (ok j _ part.1 part.2)
  apply Nat.add_le_add _ (Slicer.through_within j _ short views)
  exact someOf_steps short (fun _ _ ↦ le_rfl)

def pass (test : Wide.Slot q → Tick Bool) : List (Wide.Slot q) → Tick Nat
  | [] => ⟨0,1⟩
  | j :: tail =>
    let a := test j
    let b := pass test tail
    ⟨if a.value then b.value+1 else b.value,b.steps+a.steps+4⟩

theorem pass_value (test : Wide.Slot q → Tick Bool) (L : List (Wide.Slot q)) :
    (pass test L).value = (L.filter fun j ↦ (test j).value).length := by
  induction L with
  | nil => rfl
  | cons j tail ih =>
    cases flag : (test j).value <;> simp [pass,flag,ih]

theorem pass_steps {test : Wide.Slot q → Tick Bool} (ok : ∀ j, (test j).steps ≤ p)
    (L : List (Wide.Slot q)) : (pass test L).steps ≤ L.length * (p+4)+1 := by
  induction L with
  | nil => simp [pass]
  | cons j tail ih =>
    have step := ok j
    simp only [pass,List.length_cons,Nat.succ_mul]
    omega

theorem takes (V : Feature.Program F) (i : Wide.Slot q) (x : User m)
    (xs : List (Query (User m))) :
    (pass (check V i xs x) (List.finRange (q+1))).value = (prior F xs x i).val := by
  let L := (List.finRange (q+1)).filter fun j ↦ (check V i xs x j).value
  have seq : L.Nodup := (List.nodup_finRange _).filter _
  have table : L.toFinset = done F xs x i := by
    ext j
    simp only [L,List.mem_toFinset,List.mem_filter,List.mem_finRange,true_and,check_true]
  rw [pass_value]
  exact (List.toFinset_card_of_nodup seq).symm.trans (congrArg Finset.card table)

def read (V : Feature.Program F) (i : Wide.Slot q) (xs : List (Query (User m))) :
    Tick (Fin (size m q)) :=
  let s := Feature.splitLast xs
  match author s.value.2 with
  | none => ⟨0,s.steps+3⟩
  | some x =>
    let a := pass (check V i xs x) (List.finRange (q+1))
    let z := V.run i xs
    let n : Fin (q+2) := ⟨min a.value (q+1),by omega⟩
    ⟨name x n (suffix i z.value),s.steps+a.steps+z.steps+3*(q+1)+18⟩

theorem read_value (V : Feature.Program F) (i : Wide.Slot q) (xs : List (Query (User m))) :
    (read V i xs).value = (field F).get i xs := by
  simp only [read,Feature.splitLast_value,field]
  cases author xs.getLast? with
  | none => rfl
  | some x =>
    dsimp only
    rw [V.value]
    apply congrArg (fun n ↦ name x n _)
    apply Fin.ext
    dsimp only
    rw [takes,min_eq_left (Nat.le_of_lt_succ (prior F xs x i).isLt)]

def cost (q p : Nat) :=
  (5*(q+1)+2) + ((q+1)*(fee q p+4)+1) + p + 3*(q+1)+18

theorem read_steps (ok : V.Within p) (i : Wide.Slot q)
    (short : xs.length ≤ q+1) (views : ViewBound xs (q+1)) :
    (read V i xs).steps ≤ cost q p := by
  have head := (Feature.splitLast_steps xs).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 5 short) 2)
  simp only [read,cost]
  split
  · dsimp only
    omega
  rename_i x _
  have run := pass_steps (fun j ↦ check_steps ok i x j short views) (List.finRange (q+1))
  rw [List.length_finRange] at run
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add head run)
    (ok i xs short views)) _) _

def code (V : Feature.Program F) : Feature.Program (field F) := ⟨read V,read_value V⟩

theorem code_within (ok : V.Within p) : (code V).Within (cost q p) :=
  fun i _ len views ↦ read_steps ok i len views

end One

variable {m q p : Nat → Nat}

theorem fee_poly (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ fee (q z) (p z)) :=
  (((scan_poly (pq.add (PolyBound.const 1)) (PolyBound.const 5)).add
    (Slicer.price_poly pq)).add pp).add (PolyBound.const 6)

theorem cost_poly (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ cost (q z) (p z)) :=
  let n := pq.add (PolyBound.const 1)
  let a := ((PolyBound.const 5).mul n).add (PolyBound.const 2)
  let b := (n.mul ((fee_poly pq pp).add (PolyBound.const 4))).add (PolyBound.const 1)
  (((a.add b).add pp).add ((PolyBound.const 3).mul n)).add (PolyBound.const 18)

theorem size_poly (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ size (m z) (q z)) :=
  let n := pq.add (PolyBound.const 2)
  ((pm.add (PolyBound.const 1)).mul (n.mul n)).add (PolyBound.const 1)

abbrev Flags (m q : Nat → Nat) := Names.Fields m q (fun _ ↦ 2)

def fields (F : Flags m q) : Names.Fields m q (fun z ↦ size (m z) (q z)) :=
  fun z k ↦ field (F z k)

variable {F : Flags m q}

def codes (V : Codes F) : Codes (fields F) :=
  fun z k ↦ ⟨code (V z k).value,(V z k).steps+1⟩

theorem steady (ok : Steady F) : Steady (fields F) :=
  fun z k hk ↦ stable (ok z k hk)

theorem fast (pm : PolyBound m) (pq : PolyBound q) {V : Codes F} (ok : Fast V) :
    Fast (codes V) := by
  obtain ⟨u,pu,time⟩ := ok.timed
  refine ⟨size_poly pm pq,_,(pu.add (PolyBound.const 1)).add (cost_poly pq pu),?_⟩
  intro z k hk
  obtain ⟨bound,valid⟩ := time z k hk
  exact ⟨(Nat.add_le_add_right bound _).trans (Nat.le_add_right _ _),
    fun i xs len views ↦ (read_steps valid i len views).trans (Nat.le_add_left _ _)⟩

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
