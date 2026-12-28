module

public import Proofs.BeeKEMVariants.D1.Wire.EngineReset

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Birth Heap Roster D1Path

variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} {e : ℕ → Fin Q}

inductive Feed (Q : ℕ)
  | old (size : ℕ) (root : Node (Ref Q)) (edit : Change)
  | full (ordered : List (Fin Q))

structure Prepared (Q : ℕ) where
  size : ℕ
  root : Node (Ref Q)
  input : Input Q
  ticks : ℕ

def prepare (M : ℕ) (now : Fin Q) : Feed Q → Prepared Q
  | .old n root c =>
    let p := revise M now n root c
    let r := capture now p.out
    ⟨nextSize n c,p.out.root,r.val,16*p.steps+r.ticks+8⟩
  | .full is =>
    let p := refresh M now is
    let r := capture now p.val.out
    ⟨p.val.out.rounds+1,p.val.out.root,r.val,p.ticks+r.ticks+8⟩

def height : Feed Q → ℕ
  | .old n _ _ => Nat.clog 2 (n+1)
  | .full _ => 0

def select (tr : Trace Q M α β γ A) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (e : ℕ → Fin Q) : Feed Q :=
  let g := (tr.idx q).state.hist
  match sourceVersion (tr.idx q).book g a.author with
  | some v => .old v.n (localTree tr.flags e v 1) (action g v a)
  | none => .full ((listAt (g.publish a) (post g a)).map e)

theorem prepare_eq (tr : Trace Q M α β γ A) (pub : tr.Posted q a) (e : ℕ → Fin Q) :
    let src := select tr q a e
    let p := prepare M (e (tr.idx q).state.hist.rank) src
    let d := (tr.frame q).dirty.card
    p.size = (tr.frame q).n ∧ p.root = localTree tr.flags e (tr.frame q) 1 ∧
      p.input = here tr q a e ∧ p.ticks ≤ 64*height src+76*d+80 := by
  have eq : tr.frame q = Stage.publish (tr.idx q).book q (tr.idx q).state.hist a := by
    unfold Trace.Posted at pub
    rw [Trace.frame,Index.work,pub]
  dsimp only [select]
  cases src : sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author with
  | some v =>
    obtain ⟨head,ready,ticks,limit⟩ := revise_actual tr pub src (e := e) rfl rfl
    have cost := limit.steps
    dsimp only [prepare,height]
    refine ⟨?_,head,ready,?_⟩
    · rw [eq,Stage.publish,src]
      exact nextSize_eq _ _ _ _
    omega
  | none =>
    let g := (tr.idx q).state.hist
    let xs := listAt (g.publish a) (post g a)
    have frame : tr.frame q = D1Reset.layout q M xs := by
      rw [eq,Stage.publish,src]
      rfl
    have pos := tr.positive pub
    have len : 0 < xs.length := by rw [frame] at pos; exact pos
    obtain ⟨ok,cost⟩ := refreshed (tr.birth pub) e M len
    rw [← frame] at ok cost
    have card : (tr.frame q).dirty.card = (tr.frame q).n - 1 := by
      rw [frame,D1Reset.layout]; exact Heap.rebuild _
    obtain ⟨ready,ticks⟩ := capture_eq tr pub ok
    dsimp only [prepare,height]
    refine ⟨?_,ok.root,ready,?_⟩
    · rw [ok.count,card,Nat.sub_add_cancel pos]
    rw [ticks,cost]
    omega

end BeeKEMVariants.Dynamic.D1Wire.Engine
