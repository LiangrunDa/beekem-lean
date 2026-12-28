module

public import Proofs.BeeKEM.Security.LotteryCostFiniteProtocol
public import Proofs.BeeKEM.Security.LotterySharingEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile

open Cost (Tick scanBound scan_poly collect collect_length collect_mem collect_steps someOf
  someOf_steps someOf_true every every_true every_steps)
open Cost.Path (table_steps table_value)
open Meter.Log (fillBound fill_poly)
open Neighborhood (Coord value)
open Audit (tally tallyBound tally_steps tally_poly distinct_value
  compareBits compareBits_value compareBits_steps compareBound compare_poly)

variable {m q N d : Nat} (F : Layout m q) (xs : List (Coord m q)) (M : Mask m q)

def wires : Tick (List (Coord m q)) := collect (fun c ↦ ⟨F.switch c, 4⟩) xs

theorem wires_value : (wires F xs).value.toFinset = F.need xs.toFinset := by
  ext c
  simp only [wires, List.mem_toFinset, collect_mem, Layout.mem]

theorem wires_length : (wires F xs).value.length ≤ xs.length := collect_length _ _

theorem wires_steps (len : xs.length ≤ N) : (wires F xs).steps ≤ scanBound N 4 :=
  collect_steps len fun _ _ ↦ le_rfl

def ask (x : Coord m q) : Tick Bool :=
  someOf xs fun c ↦ ⟨decide (F.switch c = some x ∧ value M c ≠ F.base c), 10⟩

theorem ask_value (x : Coord m q) :
    (ask F xs M x).value = F.request xs.toFinset (value M) x := by
  rw [Bool.eq_iff_iff]
  simp only [ask, someOf_true, Layout.request, decide_eq_true_eq, List.mem_toFinset]

theorem ask_steps (x : Coord m q) (len : xs.length ≤ N) :
    (ask F xs M x).steps ≤ scanBound N 10 :=
  someOf_steps len fun _ _ ↦ le_rfl

def requests : Tick (Mask m q) :=
  let u := Cost.Path.table fun a ↦ ask F xs M (.inl a)
  let j := Cost.Path.table fun a ↦ ask F xs M (.inr a)
  ⟨⟨u.value, j.value⟩, u.steps + j.steps + 2⟩

theorem requests_value : value (requests F xs M).value = F.request xs.toFinset (value M) := by
  funext a
  cases a <;> simp [value, requests, table_value, ask_value]

def requestBound (m q N : Nat) :=
  fillBound (m+1) (scanBound N 10) + fillBound (q+1) (scanBound N 10) + 2

theorem requests_steps (len : xs.length ≤ N) :
    (requests F xs M).steps ≤ requestBound m q N := by
  apply Nat.add_le_add_right _ 2
  exact Nat.add_le_add (table_steps fun _ ↦ ask_steps F xs M _ len)
    (table_steps fun _ ↦ ask_steps F xs M _ len)

theorem request_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pN : PolyBound N) :
    PolyBound (fun z ↦ requestBound (m z) (q z) (N z)) :=
  let one := PolyBound.const 1
  let ask := scan_poly pN (PolyBound.const 10)
  ((fill_poly (pm.add one) ask).add (fill_poly (pq.add one) ask)).add (PolyBound.const 2)

def consistent : Tick Bool :=
  let switches := requests F xs M
  let check := every xs fun a ↦
    ⟨decide (F.read (value switches.value) a = value M a), 16⟩
  ⟨check.value, switches.steps + check.steps + 2⟩

theorem consistent_value : (consistent F xs M).value = F.fits xs.toFinset (value M) := by
  rw [Bool.eq_iff_iff]
  simp only [consistent, requests_value, every_true, Layout.fits, CoveringArray.Agrees,
    decide_eq_true_eq, List.mem_toFinset]

def consistentBound (m q N : Nat) := requestBound m q N + scanBound N 16 + 2

theorem consistent_steps (len : xs.length ≤ N) :
    (consistent F xs M).steps ≤ consistentBound m q N := by
  apply Nat.add_le_add_right _ 2
  exact Nat.add_le_add (requests_steps F xs M len) (every_steps len fun _ _ ↦ le_rfl)

variable (d : Nat)

def candidate : Tick Bool :=
  let raw := wires F xs
  let n := tally raw.value
  let fits := consistent F xs M
  ⟨decide (n.value ≤ d) && fits.value, raw.steps + n.steps + fits.steps + 5⟩

theorem candidate_value :
    (candidate F xs M d).value =
      (decide ((F.need xs.toFinset).card ≤ d) && F.fits xs.toFinset (value M)) := by
  simp only [candidate, tally, distinct_value, wires_value, consistent_value]

def candidateBound (m q N : Nat) :=
  scanBound N 4 + tallyBound N + consistentBound m q N + 5

theorem candidate_steps (len : xs.length ≤ N) :
    (candidate F xs M d).steps ≤ candidateBound m q N := by
  apply Nat.add_le_add_right _ 5
  exact Nat.add_le_add (Nat.add_le_add (wires_steps F xs len)
    (tally_steps _ ((wires_length F xs).trans len))) (consistent_steps F xs M len)

theorem candidate_poly {m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pN : PolyBound N) :
    PolyBound (fun z ↦ candidateBound (m z) (q z) (N z)) :=
  let verify := ((request_poly pm pq pN).add (scan_poly pN (PolyBound.const 16))).add
    (PolyBound.const 2)
  (((scan_poly pN (PolyBound.const 4)).add (tally_poly pN)).add verify).add (PolyBound.const 5)

variable {d} (b : Fin (size m q d))

def compare : Tick Bool :=
  let raw := wires F xs
  let switches := requests F xs M
  let pass := compareBits b switches.value raw.value
  ⟨pass.value, raw.steps + switches.steps + pass.steps + 4⟩

theorem compare_value :
    (compare F xs M b).value = CoveringArray.hit (F.need xs.toFinset)
      (F.request xs.toFinset (value M)) (seedEquiv m q d b) := by
  simp only [compare, compareBits_value, wires_value, requests_value]

def comparePrice (m q N d : Nat) :=
  scanBound N 4 + requestBound m q N + compareBound N d + 4

theorem compare_steps (len : xs.length ≤ N) :
    (compare F xs M b).steps ≤ comparePrice m q N d := by
  apply Nat.add_le_add_right _ 4
  exact Nat.add_le_add (Nat.add_le_add (wires_steps F xs len) (requests_steps F xs M len))
    (compareBits_steps _ _ _ ((wires_length F xs).trans len))

theorem compare_price_poly {m q N d : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pN : PolyBound N) (pd : PolyBound d) :
    PolyBound (fun z ↦ comparePrice (m z) (q z) (N z) (d z)) :=
  let four := PolyBound.const 4
  (((scan_poly pN four).add (request_poly pm pq pN)).add (compare_poly pN pd)).add four

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile
