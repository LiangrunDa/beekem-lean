module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireRead

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire

variable {M b : ℕ} {c : Code Word} {f : Codec.Field c} {x : Fin M} {group : Word}

def decodeTicks (x : Fin M) (f : Codec.Field c) (b : ℕ) (w : Word) :=
  (readPrefix x f b w).2.2.2.2

def spending (cost : Word → ℕ) (xs : List Word) := (xs.map cost).sum

def limit (xs : List Word) := 8000*(xs.map List.length).sum + 24*xs.length

structure DecodeCost (x : Fin M) (f : Codec.Field c) (b : ℕ) (group : Word)
    (xs : List Word) : Prop where
  ordinary : spending (decodeTicks x f b) xs ≤ limit xs
  checked : ∀ auth : Meta.Auth M,
    spending (fun w ↦ (read x f b auth group w).ticks) xs ≤ limit xs ∧
      spending (fun w ↦ (read x f b auth group w).checks) xs = xs.length

theorem DecodeCost.nil (x : Fin M) (f : Codec.Field c) (b : ℕ) (group : Word) :
    DecodeCost x f b group [] := ⟨le_rfl,fun _ ↦ ⟨le_rfl,rfl⟩⟩

theorem DecodeCost.append {xs ys : List Word} (one : DecodeCost x f b group xs)
    (two : DecodeCost x f b group ys) : DecodeCost x f b group (xs++ys) := by
  have add (cost : Word → ℕ) :
      spending cost (xs++ys) = spending cost xs + spending cost ys := by
    rw [spending,List.map_append,List.sum_append]
    rfl
  have lhs : limit (xs++ys) = limit xs + limit ys := by
    simp only [limit,List.map_append,List.sum_append,List.length_append]
    omega
  constructor
  · rw [lhs,add]
    exact Nat.add_le_add one.ordinary two.ordinary
  intro auth
  rw [add,add,lhs,List.length_append]
  exact ⟨Nat.add_le_add (one.checked auth).1 (two.checked auth).1,
    congrArg₂ (· + ·) (one.checked auth).2 (two.checked auth).2⟩

theorem one_cost {v : Meta.Frame (Fin M)} {w : Word} {msg : Named M Word Word}
    (ok : Parsed f b v w msg) (x : Fin M) : DecodeCost x f b v.group [w] := by
  have width : limit [w] = 8000*w.length+24 := by simp [limit]
  obtain ⟨t,le,val⟩ := ok.slice x []
  rw [List.append_nil] at val
  constructor
  · rw [width]
    simpa only [spending,List.map_singleton,List.sum_singleton,decodeTicks,val] using
      (show decodeTicks x f b w ≤ 8000*w.length+24 by rw [decodeTicks,val]; exact le)
  intro auth
  rw [width]
  simp only [spending,List.map_singleton,List.sum_singleton,List.length_singleton]
  exact (ok.verified x auth).2

end BeeKEMVariants.Dynamic.D1ReadWire
