module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}
variable {f : Codec.Field k} {auth : Meta.Auth M} {fee : Fee M} {group : Word}

def extend (s : IndexState M) (ws : List (Frame M)) := (Wire.stream s (ws.map some)).1

theorem extend_cons (s : IndexState M) (v : Frame M) (ws : List (Frame M)) :
    extend s (v :: ws) = extend (Wire.process s v).state ws := rfl

theorem extend_append (s : IndexState M) (vs ws : List (Frame M)) :
    extend s (vs ++ ws) = extend (extend s vs) ws := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    rw [List.cons_append,extend_cons,extend_cons,ih]

structure Continued (x : Fin M) (k : Code Word) (b : ℕ) (pool : Frame M → Prop)
    (vs : List (Frame M)) (s : IndexState M) (d : Store M) (ws : List (Frame M))
    (e : Store M) : Prop where
  covers : Covers x k b pool (vs ++ ws) (extend s ws) e
  grows : s.book.Extends (extend s ws).book
  unchanged : (extend s ws).cache = s.cache
  retains : ∀ ⦃h a⦄, s.cell h = some a →
    (extend s ws).cell h = some a ∧ e.raw h = d.raw h
  bits : (extend s ws).book.bits ≤ s.book.bits + weightBits x ws

variable {ws : List (Frame M)} {e : Store M}

theorem more (ok : Covers x k b pool vs s d) (made : ∀ v ∈ ws, pool v)
    (valid : ∀ v ∈ ws, Certified x f b auth group v) (fee : Fee M) :
    Continued x k b pool vs s d ws (run x f b auth fee group d (packets x ws)).state := by
  induction ws generalizing vs s d with
  | nil =>
    refine ⟨?_,.id _,rfl,fun _ _ h ↦ ⟨h,rfl⟩,le_rfl⟩
    rw [List.append_nil]
    exact ok
  | cons v ws ih =>
    have head := (valid v (List.mem_cons_self ..)).received d fee
    have step := Wire.process_spec ok.valid v
    have next := ok.advance (made _ (List.mem_cons_self ..))
    rw [← head.state] at next
    have tail := ih next (fun _ h ↦ made _ (List.mem_cons_of_mem _ h))
      (fun _ h ↦ valid _ (List.mem_cons_of_mem _ h))
    have cover := tail.covers
    rw [List.append_assoc,List.singleton_append] at cover
    refine ⟨cover,step.grows.trans tail.grows,tail.unchanged.trans step.cache,?_,?_⟩
    · intro j r occ
      obtain ⟨full,same⟩ := ok.retains occ v
      rw [← head.state] at same
      obtain ⟨endCell,endRaw⟩ := tail.retains full
      exact ⟨endCell,endRaw.trans same⟩
    have prior := step.bits
    have mass := Wire.combined_bits x v
    have rest := tail.bits
    rw [extend_cons]
    simp only [weightBits,List.map_cons,List.sum_cons] at rest ⊢
    omega

theorem Continued.stable (c : Continued x k b pool vs s d ws e)
    (ok : Covers x k b pool vs s d) (stored : s.cell h = some a) :
    e.localDir.cell h = d.localDir.cell h ∧ e.openAt h = d.openAt h := by
  obtain ⟨occupied,bytes⟩ := c.retains stored
  have left := (ok.layout.cell _ (ok.valid.live stored)).trans stored
  have right := (c.covers.layout.cell _ (c.covers.valid.live occupied)).trans occupied
  exact ⟨right.trans left.symm,by rw [Store.openAt,Store.openAt,right,left,bytes]⟩

open scoped Classical in
theorem Continued.arrival (c : Continued x k b pool vs s d ws e)
    (unq : Unique pool) (made : pool v) (slot : s.book.resolve (address v) = some h) :
    (extend s ws).book.resolve (address v) = some h ∧
      e.openAt h = if v ∈ vs ++ ws then some (expected x k b v) else none :=
  ⟨c.grows.address slot,c.covers.read unq made (c.grows.address slot)⟩

end BeeKEMVariants.Dynamic.Delivery
