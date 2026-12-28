module

public import Proofs.BeeKEMVariants.D1.Wire.EngineCursor

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

abbrev Hint := Option Word
abbrev Aside := Hint × Hint

structure Guide where
  root : Hint
  rows : List Aside

def given (own : Word) (h : Hint) (j : ℕ) (c : List Keyed) : Codec.Meter (Word × List Keyed) :=
  let hit := seek j c
  ⟨(hit.val.1.getD (h.getD own),hit.val.2),hit.ticks+6⟩

theorem given_cost (own : Word) (h : Hint) (j : ℕ) (c : List Keyed) :
    let v := given own h j c
    v.ticks + 8*v.val.2.length ≤ 16 + 8*c.length := by
  have le := seek_cost j c
  dsimp only [given] at le ⊢
  omega

def mask (p : Packet Word Word) :=
  (p.boxes false).elim 0 (fun x ↦ x.2.length) + (p.boxes true).elim 0 (fun x ↦ x.2.length)

def masks : Patch Word Word → ℕ
  | [] => 0
  | (_,p)::xs => mask p + masks xs

theorem masks_le (k : Code Word) (b : ℕ) (xs : Patch Word Word) :
    masks xs ≤ (write k (fixed id b) xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rcases x with ⟨i,x⟩
    change masks ((i,x)::xs) ≤ (writePacket k (fixed id b) x ++ write k (fixed id b) xs).length
    rw [masks,List.length_append]
    refine Nat.add_le_add ?_ ih
    cases hl : x.boxes false <;> cases hr : x.boxes true <;>
      simp only [mask,writePacket,hl,hr,Option.elim_none,Option.elim_some,
        List.length_append,List.length_nil,encodeBox,fixed,id_eq] <;> omega

variable (C : Local) (z M : ℕ) (own : Word)

def emit : List Keyed → List Aside → List Keyed → Patch Word Word → Run (Patch Word Word)
  | [],_,_,tail => ⟨tail,⟨0,0,0,0⟩,2⟩
  | r::rs,hs,c,tail =>
    let h := hs.headD (none,none)
    let j := r.id <<< 1
    let l := given own h.1 j c
    let a := makeCipher C z r.left l.val.1 r.pair.2
    let u := given own h.2 (j+1) l.val.2
    let b := makeCipher C z r.right u.val.1 r.pair.2
    let w := emit rs hs.tail u.val.2 tail
    ⟨(M-r.id,parentPacket r.pair.1 a.val b.val)::w.val,
      a.cost.plus (b.cost.plus w.cost),l.ticks+a.ticks+u.ticks+b.ticks+w.ticks+28⟩

theorem emit_calls (rs : List Keyed) (hs : List Aside) (c : List Keyed) (tail : Patch Word Word) :
    (emit C z M own rs hs c tail).cost = ⟨2*rs.length,2*rs.length,2*rs.length,0⟩ := by
  induction rs generalizing hs c with
  | nil => rfl
  | cons r rs ih =>
    simp only [emit,ih,List.length_cons]
    simp only [Counts.plus,makeCipher,Counts.mk.injEq,and_true]
    omega

theorem emit_cost (rs : List Keyed) (hs : List Aside) (c : List Keyed)
    (tail : Patch Word Word) :
    let w := emit C z M own rs hs c tail
    w.ticks ≤ 100*rs.length + 8*c.length + 9*masks w.val + 2 := by
  induction rs generalizing hs c with
  | nil =>
    simp only [emit,List.length_nil]
    omega
  | cons r rs ih =>
    let h := hs.headD (none,none)
    let j := r.id <<< 1
    let l := given own h.1 j c
    let u := given own h.2 (j+1) l.val.2
    have lfee := given_cost own h.1 j c
    have rfee := given_cost own h.2 (j+1) l.val.2
    have a := seal_cost C z r.left l.val.1 r.pair.2
    have b := seal_cost C z r.right u.val.1 r.pair.2
    have rest := ih hs.tail u.val.2
    dsimp only [u,l,h,j] at lfee rfee a b rest
    simp only [emit,List.length_cons,masks,mask,parentPacket,Bool.false_eq_true,
      ite_false,ite_true,Option.elim_some]
    omega

end BeeKEMVariants.Dynamic.D1Wire.Engine
