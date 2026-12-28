module

public import Proofs.BeeKEMVariants.D1.Wire.EngineEmit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Birth

variable {n b : ℕ} {d : Finset ℕ} (C : Local) (z : ℕ) (t : Coins n b)

def target (d : Finset ℕ) (base : ℕ → Hint) (own : Word) (pairs : Keys) (i : ℕ) :=
  if i ∈ d then (pairs i).1 else (base i).getD own

def arms (base : ℕ → Hint) (i : ℕ) : Aside := (base (2*i),base (2*i+1))

def guide (d : Finset ℕ) (base : ℕ → Hint) : Guide :=
  ⟨base 1,(d.sort (· ≤ ·)).map (arms base)⟩

def Hits (d : Finset ℕ) (pairs : Keys) :=
  ∀ i ∈ d, pairs i = Open.pair C z (t.key i)

theorem hits (d : Finset ℕ) :
    Hits C z t d (keys C z t (d.sort (· ≤ ·))).value :=
  fun _ h ↦ keys_hit C z t _ ((Finset.mem_sort _).mpr h)

variable {C z t} {pairs : Keys} {lo : ℕ} {c : List Keyed}
    (base : ℕ → Hint) (own : Word)

theorem given_spec (cur : Cursor C z t d lo c) (matchKey : Hits C z t d pairs)
    {j : ℕ} (le : lo < j) :
    let r := given own (base j) j c
    r.val.1 = target d base own pairs j ∧ Cursor C z t d j r.val.2 := by
  obtain ⟨h,after⟩ := Cursor.next C z t cur le
  refine ⟨?_,after⟩
  by_cases hd : j ∈ d
  · simp only [given,h,target,ite_eq_left hd,matchKey j hd,Option.getD_some]
  simp only [given,h,target,ite_eq_right hd,Option.getD_none]

theorem box_eq (C : Local) (z : ℕ) (s : Bits n) (pk m : Word) :
    (makeCipher C z (List.ofFn s) pk m).val = (boxOf C z s pk m).value :=
  congrArg Work.value (seal_eq C z s pk m)

theorem emit_eq (M : ℕ) (is : List ℕ) (tail : Patch Word Word)
    (ordered : is.Pairwise (· < ·)) (sub : ∀ i ∈ is, i ∈ d)
    (matchKey : Hits C z t d pairs) (cur : Cursor C z t d lo c)
    (smaller : ∀ i ∈ is, lo < 2*i) :
    (emit C z M own (is.map (keyed C z t)) (is.map (arms base)) c tail).val =
      (rows C z t M pairs (target d base own pairs) is).value ++ tail := by
  induction is generalizing lo c with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi,ord⟩ := List.pairwise_cons.mp ordered
    have ki := matchKey i (sub i (List.mem_cons_self ..))
    have h := given_spec base own cur matchKey (smaller i (List.mem_cons_self ..))
    have r := given_spec base own h.2 matchKey (Nat.lt_succ_self _)
    have go := ih ord (fun j hj ↦ sub j (List.mem_cons_of_mem _ hj)) r.2
      (fun j hj ↦ by have := hi j hj; omega)
    dsimp only at h r go
    simp only [List.map_cons,emit,List.headD_cons,List.tail_cons]
    have kid : (keyed C z t i).id = i := rfl
    rw [kid,Codec.twice,arms]
    simp only [h.1,r.1,go]
    simp only [keyed,box_eq,rows,next,done,ki,side,Bool.false_eq_true,
      ite_false,ite_true,List.cons_append]

end BeeKEMVariants.Dynamic.D1Wire.Engine
