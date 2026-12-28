module

public import Proofs.BeeKEMVariants.D1.Wire.EngineSend

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Birth Heap

variable {n b M : ℕ} (C : Local) (z : ℕ) (t : Coins n b)

def expected (M : ℕ) (d : Finset ℕ) (live : Bool) (base : ℕ → Hint) : Entropy.Result b :=
  let is := d.sort (· ≤ ·)
  let own := (personal C z t live).value
  let pairs := (keys C z t is).value
  let pub := target d base own.1 pairs
  (Entropy.complete C z t M live pub own (rows C z t M pairs pub is).value).value

theorem run_value (d : Finset ℕ) (live : Bool) (base : ℕ → Hint)
    (positive : ∀ i ∈ d, 0 < i) :
    (run C z M live (guide d base) (D1Tape.describe live (d.sort (· ≤ ·)) t)).val =
      raw (expected C z t M d live base) := by
  let is := d.sort (· ≤ ·)
  have sub : ∀ i ∈ is, i ∈ d := fun _ h ↦ (Finset.mem_sort _).mp h
  have pos : ∀ i ∈ is, 1 < 2*i := fun i h ↦ by have := positive i (sub _ h); omega
  have cur := initial C z t d
  have ok := hits C z t d
  cases live with
  | false =>
    have e := emit_eq base [] M is [] d.sortedLT_sort.pairwise sub ok cur
      (fun i h ↦ Nat.lt_trans (by decide) (pos i h))
    dsimp only [is] at e
    simp only [run,guide,D1Tape.describe,Bool.false_eq_true,ite_false,allocate_map,e,
      expected,Entropy.complete,personal,finish,done,raw,Option.map_none,List.append_nil]
  | true =>
    let own := Open.pair C z t.own
    have root := given_spec base own.1 cur ok (Nat.zero_lt_one)
    have e := emit_eq base own.1 M is [(0,memberPacket own.1)] d.sortedLT_sort.pairwise
      sub ok root.2 pos
    dsimp only [is,own,Open.pair] at root e
    simp only [run,guide,D1Tape.describe,ite_true,allocate_map,e,root.1,box_eq,
      expected,Entropy.complete,personal,finish,done,raw,Option.map_some]
    rfl

def outside (v : Version 1 M) (rank : ℕ) (past : View) (old : ℕ → Patch Word Word)
    (i : ℕ) : Hint :=
  if i ∈ v.dirty then none else
  if i < v.n then some (((Recover.latestPacket old past (M-i)).bind Packet.recipient).getD [])
  else
    match v.nodes i with
    | .leaf (.inl j) =>
      if j = rank then none else some ((((old j).lookup 0).bind Packet.recipient).getD [])
    | _ => some []

theorem outside_target (v : Version 1 M) (rank : ℕ) (past : View)
    (old : ℕ → Patch Word Word) (inside : v.dirty ⊆ parents v.n) (own : Word) (pairs : Keys) :
    target v.dirty (outside v rank past old) own pairs =
      destination v rank past old own (fun i ↦ (pairs i).1) := by
  funext i
  by_cases h : i ∈ v.dirty
  · have small := (Finset.mem_Ico.mp (inside h)).2
    simp only [target,destination,ite_eq_left small,ite_eq_left h]
  simp only [target,outside,destination,ite_eq_right h]
  split
  · rfl
  cases v.nodes i with
  | fork => rfl
  | leaf sym =>
    cases sym with
    | inr => rfl
    | inl j => by_cases same : j = rank <;> simp [same]

theorem run_eq (v : Version 1 M) (rank : ℕ) (past : View) (old : ℕ → Patch Word Word)
    (live : Bool) (inside : v.dirty ⊆ parents v.n) :
    let batch := D1Tape.describe live (v.dirty.sort (· ≤ ·)) t
    let r := run C z M live (guide v.dirty (outside v rank past old)) batch
    r.val = raw (Entropy.produce C z t v rank past old live).value ∧
      asWork b r = Entropy.produce C z t v rank past old live := by
  have pos : ∀ i ∈ v.dirty, 0 < i := fun _ h ↦ (Finset.mem_Ico.mp (inside h)).1
  have val := run_value (M := M) C z t v.dirty live (outside v rank past old) pos
  simp only [expected,outside_target v rank past old inside] at val
  have e : (Entropy.produce C z t v rank past old live).cost = calls v.dirty.card live :=
    send_cost C z t v rank past old live
  dsimp only
  refine ⟨val,?_⟩
  rw [asWork,val]
  change Work.mk (restore b (raw (Entropy.produce C z t v rank past old live).value)) _ = _
  rw [restore_raw,run_calls]
  simp only [D1Tape.describe,List.length_map,Finset.length_sort,← e]

end BeeKEMVariants.Dynamic.D1Wire.Engine
