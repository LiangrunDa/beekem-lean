module

public import Proofs.BeeKEM.Security.CommonCostSample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected

open IdealSecret
open AllowedTargets (combine)
open Meter.Actor (Code Tagged select)
open Lottery (Short)

section Merge

variable {P : Suite} {W : Type} {n h N Q w L p d : Nat}

def mergeRaw {D : Fin d → Raw.Cells P W n h N Q} (V : ∀ i, Raw.Machine.Code (D i))
    (fee : Nat) : Raw.Machine.Code (combine D) :=
  fun j b ↦
    let t := finProdFinEquiv.symm j
    let r := V t.1 t.2 b
    { run := fun pool side vs us ↦
        let y := r.run pool side vs us
        ⟨y.value,y.steps+8+fee⟩
      correct := r.correct }

def mergeFlex {D : Fin d → Flex.Cells P W n h N Q} (V : ∀ i, Flex.Machine.Code (D i))
    (fee : Nat) : Flex.Machine.Code (combine D) :=
  fun j b ↦
    let t := finProdFinEquiv.symm j
    let r := V t.1 t.2 b
    { run := fun pool side aux vs us ↦
        let y := r.run pool side aux vs us
        ⟨y.value,y.steps+8+fee⟩
      correct := r.correct }

theorem mergeRaw_steps {D : Fin d → Raw.Cells P W n h N Q}
    {V : ∀ i, Raw.Machine.Code (D i)} (cost : ∀ i, Raw.Machine.Limited (V i) p) (fee : Nat) :
    Raw.Machine.Limited (mergeRaw V fee) (p+8+fee) := by
  intro j b pool side vs us
  let t := finProdFinEquiv.symm j
  exact Nat.add_le_add_right (Nat.add_le_add_right (cost t.1 t.2 b pool side vs us) 8) fee

theorem mergeFlex_steps {D : Fin d → Flex.Cells P W n h N Q}
    {V : ∀ i, Flex.Machine.Code (D i)} (cost : ∀ i, Flex.Machine.Limited (V i) p) (fee : Nat) :
    Flex.Machine.Limited (mergeFlex V fee) (p+8+fee) := by
  intro j b pool side aux vs us
  let t := finProdFinEquiv.symm j
  exact Nat.add_le_add_right (Nat.add_le_add_right (cost t.1 t.2 b pool side aux vs us) 8) fee

end Merge

section Menu

variable {P : Suite} {σ : Type} {m q k n h w L p b u : Nat} {C : Menu m q w} {use : Access m}
    (C : Menu m q w) (Lpos : 0 < L) (k : Nat) (use : Access m)
    (hh : 0 < h) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (fill : P.SK) (pad : Bits n)

def rawCells (A : Player P n m) :=
  combine fun s : Fin (w^L) ↦
    combine (rawSet ((C.draw Lpos s).design k use) hh e fill A pad)

def flexCells (A : Derived.Tagged P n m q) :=
  combine fun s : Fin (w^L) ↦
    combine (flexSet ((C.draw Lpos s).design k use) hh enc fill A pad)

variable {C use} (V : Source C) (U : AccessCode use) (A : Code P m n σ) (B : Tagged P m n q σ)

def raw : Raw.Machine.Code (rawCells C Lpos k use hh e fill pad (A.player (q+1))) :=
  mergeRaw (fun s ↦ ((V.draw Lpos s).program U k).raw hh fill pad e A) (samplePrice w L)

def flex : Flex.Machine.Code (flexCells C Lpos k use hh enc fill pad (select B)) :=
  mergeFlex (fun s ↦ ((V.draw Lpos s).program U k).flex hh fill B pad enc) (samplePrice w L)

def charge (m q h w L b p u : Nat) :=
  Program.bound q h (Wide.count m q h) (Source.price m q L (b+8) p) u + 8 + samplePrice w L

theorem rawLimited (build : V.Within b) (access : U.Within p) (price : A.Within (q+1) u) :
    Raw.Machine.Limited (raw Lpos k hh e fill pad V U A) (charge m q h w L b p u) :=
  mergeRaw_steps (V := fun s ↦ ((V.draw Lpos s).program U k).raw hh fill pad e A)
    (fun s ↦ ((V.draw Lpos s).program U k).rawLimited hh fill pad e A
      ((V.draw Lpos s).within U k (V.draw_within _ _ build) access) price) _

theorem flexLimited (build : V.Within b) (access : U.Within p) (price : Meter.Actor.Fits B u) :
    Flex.Machine.Limited (flex Lpos k hh enc fill pad V U B) (charge m q h w L b p u) :=
  mergeFlex_steps (V := fun s ↦ ((V.draw Lpos s).program U k).flex hh fill B pad enc)
    (fun s ↦ ((V.draw Lpos s).program U k).flexLimited hh fill B pad enc
      ((V.draw Lpos s).within U k (V.draw_within _ _ build) access) price) _

theorem charge_poly {m q h w L b p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pl : PolyBound L)
    (pb : PolyBound b) (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ charge (m z) (q z) (h z) (w z) (L z) (b z) (p z) (u z)) :=
  let lookup := Source.price_poly pm pq pl (pb.add (PolyBound.const 8)) pp
  ((Engine.cost_poly pm pq ph lookup pu).add (PolyBound.const 8)).add (sample_poly pw pl)

end Menu

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected
