module

public import Proofs.BeeKEMVariants.D1.Wire.CodecSubmit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret PPT Stage Controller

variable {Q M n b : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P S W A : Type}

theorem order_submit (tr : Trace Q M P S W A) (pub : tr.Posted q a) :
    let h := (tr.idx q).state.hist
    let v := Recover.layout (h.publish a) h.rank
    let k := ordered (tr.frame q).n (Meta.actionData tr q a)
    k.val = v.dirty.sort (· ≤ ·) ∧ k.ticks ≤ 22*((tr.frame q).dirty.card+1) := by
  have eq := ordered_spec (admissible_edit tr pub)
  rw [Meta.dirty_eq tr pub] at eq
  dsimp only
  rw [public_layout tr pub]
  exact eq

def enclose (M : ℕ) (live : Bool) (own : Word) (top : Word × Word) (xs : Patch Word Word) :
    Meter (Patch Word Word) :=
  if live then
    let tail := push xs [(0,memberPacket own)]
    ⟨(M,sessionPacket top)::tail.val,tail.ticks+12⟩
  else ⟨xs,2⟩

theorem enclose_cost (M : ℕ) (live : Bool) (own : Word) (top : Word × Word)
    (xs : Patch Word Word) :
    (enclose M live own top xs).ticks ≤ 5*xs.length+13 := by
  cases live <;> simp only [enclose,Bool.false_eq_true,ite_false,ite_true,push_cost] <;> omega

theorem finish_value (C : Local) (z : ℕ) (tape : Coins n b) (M : ℕ)
    (live : Bool) (pub : ℕ → Word) (own : Word) (xs : Patch Word Word) :
    (finish C z tape M live pub own xs).value =
      if live then
        let top := (boxOf C z tape.last (pub 1) (sample tape.word).value).value
        (enclose M true own top xs).val
      else xs := by
  cases live <;> simp only [finish,done,next,ite_true,Bool.false_eq_true,ite_false,enclose,push_val]

theorem rows_count (C : Local) (z : ℕ) (tape : Coins n b) (M : ℕ)
    (pairs : Keys) (pub : ℕ → Word) (is : List ℕ) :
    (rows C z tape M pairs pub is).value.length = is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [rows,next,done,List.length_cons]
    exact congrArg Nat.succ ih

theorem order_finish_cost (tr : Trace Q M P S W A) (pub : tr.Posted q a)
    (C : Local) (z : ℕ) (tape : Coins n b) (pairs : Keys) (lookup : ℕ → Word)
    (own : Word) (top : Word × Word) :
    let k := ordered (tr.frame q).n (Meta.actionData tr q a)
    let xs := (rows C z tape M pairs lookup k.val).value
    k.ticks + (enclose M a.row.isSome own top xs).ticks ≤ 35*((tr.frame q).dirty.card+1) := by
  obtain ⟨eq,c⟩ := ordered_spec (admissible_edit tr pub)
  rw [Meta.dirty_eq tr pub] at eq c
  let ids := (ordered (tr.frame q).n (Meta.actionData tr q a)).val
  have h := enclose_cost M a.row.isSome own top (rows C z tape M pairs lookup ids).value
  rw [rows_count,show ids = _ from eq,Finset.length_sort] at h
  dsimp only [ids] at h ⊢
  rw [eq]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Codec
