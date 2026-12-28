module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleOnline

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

structure Batch (U : Type) where
  out : List (Request U)
  frames : ℕ

namespace Batch

variable {U ι : Type} {n w k : ℕ}

def block (qs : List (Request U)) : Batch U :=
  ⟨qs,qs.length+1⟩

def bill (n : ℕ) (a : Batch U) : Batch U :=
  ⟨a.out,a.frames+n⟩

def next (a b : Batch U) : Batch U :=
  ⟨a.out ++ b.out,a.frames + b.frames + a.out.length + 1⟩

def chain (f : ι → Batch U) : List ι → Batch U
  | [] => block []
  | i :: is => (f i).next (chain f is)

def each (n : ℕ) (f : Fin n → Batch U) : Batch U :=
  bill (n+1) (chain f (List.finRange n))

theorem chain_out (f : ι → Batch U) (is : List ι) :
    (chain f is).out = is.flatMap fun i ↦ (f i).out := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [chain,next,List.flatMap_cons]; simp only [ih]

theorem each_out (n : ℕ) (f : Fin n → Batch U) :
    (each n f).out = (List.finRange n).flatMap fun i ↦ (f i).out :=
  chain_out ..

theorem chain_bound (f : ι → Batch U) (is : List ι)
    (cost : ∀ i, (f i).frames ≤ k) (size : ∀ i, (f i).out.length ≤ w) :
    (chain f is).out.length ≤ w * is.length ∧
    (chain f is).frames ≤ (k+w+1)*is.length + 1 := by
  induction is with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons i is ih =>
    simp only [chain,next,List.length_append,List.length_cons,Nat.mul_succ]
    have := cost i
    have := size i
    omega

theorem each_bound (n : ℕ) (f : Fin n → Batch U)
    (cost : ∀ i, (f i).frames ≤ k) (size : ∀ i, (f i).out.length ≤ w) :
    (each n f).out.length ≤ w*n ∧
    (each n f).frames ≤ (k+w+2)*n + 2 := by
  have lim := chain_bound f (List.finRange n) cost size
  rw [List.length_finRange] at lim
  refine ⟨lim.1,?_⟩
  rw [each,bill,show k+w+2 = k+w+1+1 from rfl,Nat.succ_mul]
  dsimp only
  omega

end Batch

end BeeKEMVariants.Dynamic.D1ReadySchedule
