module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckReceiptList
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointCheckSwitchActor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Check

namespace Switch

open Live.Wave
open Paths (Path verifyList)

variable {P : Suite} {Ω : Type} {n : Nat}

open Receipt (Kind Reflects Walk)
open Growing.RepeatedRecovery.Broadcast.CommonRound

def offset (reset : Bool) : Nat := if reset then 23 else 15

def receipts (spill reset : Bool) :=
  Receipt.list none ∅ 0 (steps spill reset)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem positions (spill reset : Bool) :
    (receipts spill reset)[8]? = some (if spill then .ordinary else .reveal 1 2) ∧
    (receipts spill reset)[offset reset]? = some (.challenge 0 (target reset) 0) ∧
    (receipts spill reset)[offset reset+1]? = some (.challenge 1 (target reset+1) 1) := by
  cases spill <;> cases reset <;> decide +kernel

variable {spill : Bool} {C : Choice P n} {hello : Response (User 2) P n}
    {rs : List (Request (User 2))} {ys : Responses P n} {b : Bool}

theorem resumed (path : Walk ((actor spill C).player 31 hello) rs ys b) :
    ∃ a t : Responses P n, a.length = 13 ∧ ys = a ++ t ∧
      let reset := (C.reset (hello :: a)).value
      rs = steps spill reset ∧ t.length = (finish reset).length ∧ b = (C.judge (hello :: ys)).value := by
  rw [compiled] at path
  obtain ⟨a,rest,t,rfl,rfl,len,tail⟩ := path.performed
  let reset := (C.reset (hello :: a)).value
  obtain ⟨eq,len',final⟩ := Receipt.Walk.last (front := finish reset)
    (hist := hello :: a) (judge := fun xs ↦ (C.judge xs).value) tail
  exact ⟨a,t,len,rfl,congrArg _ eq,len',final⟩

variable {reset : Bool} {out : Public.Root (User 2) P → Bits (n+1)}
    {policy : ReadTree.Policy (Bits (n+1))} {ys : Responses P (n+1)}

def Chosen (out : Public.Root (User 2) P → Bits (n+1)) (spill hidden reset : Bool) : Prop :=
  if spill then reset = hidden else
    ∃ p, p.author = 1 ∧ p.op = 2 ∧ reset = out p 0

theorem branch {a t : Responses P (n+1)} (hidden : Bool) {hello : Response (User 2) P (n+1)}
    (hit : List.Forall₂ (Reflects out policy) (receipts spill reset) (a ++ t))
    (len : a.length = 13) (eq : reset = (first (hello :: a) 9 hidden).value) :
    Chosen out spill hidden reset := by
  have pos := (positions spill reset).1
  have old : (a++t)[8]? = a[8]? := List.getElem?_append_left (by omega)
  cases spill
  · obtain ⟨p,author,op,ok⟩ := Receipt.disclosed hit pos
    rw [old] at ok
    exact ⟨p,author,op,by simpa only [first,List.getElem?_cons_succ,ok] using eq⟩
  obtain ⟨r,ok⟩ := Receipt.standard hit pos
  rw [old] at ok
  simpa only [Chosen,↓reduceIte,first,List.getElem?_cons_succ,ok] using eq

def Voted (out : Public.Root (User 2) P → Bits (n+1)) (policy : ReadTree.Policy (Bits (n+1)))
    (vote : Bool → Bool → Bool) (reset b : Bool) : Prop :=
  ∃ l r, l.author = 0 ∧ l.op = target reset ∧ r.author = 1 ∧ r.op = target reset+1 ∧
    b = vote ((policy (target reset-1) 0 (out l)) 0) ((policy (target reset) 1 (out r)) 0)

theorem picked {hidden : Bool} {hello : Response (User 2) P (n+1)}
    {vote : Bool → Bool → Bool}
    (hit : List.Forall₂ (Reflects out policy) (receipts spill reset) ys)
    (len : ys.length = 13 + (finish reset).length)
    (eq : b = ((bits P n hidden vote).judge (hello :: ys)).value) :
    Voted out policy vote reset b := by
  obtain ⟨_,f,g⟩ := positions spill reset
  obtain ⟨l,a,u,x⟩ := Receipt.challenged hit f
  obtain ⟨r,c,v,y⟩ := Receipt.challenged hit g
  refine ⟨l,r,a,u,c,v,eq.trans ?_⟩
  have size : (hello :: ys).length = 24 ∧ offset reset+1 = 16 ∨
      (hello :: ys).length = 32 ∧ offset reset+1 = 24 := by
    cases reset <;> rw [List.length_cons,len] <;> decide
  exact bit_vote hidden vote _ size x y

theorem recorded {hidden : Bool} {hello : Response (User 2) P (n+1)}
    {vote : Bool → Bool → Bool}
    (path : Walk ((actor spill (bits P n hidden vote)).player 31 hello) rs ys b)
    (hit : List.Forall₂ (Reflects out policy) (Receipt.list none ∅ 0 rs) ys) :
    ∃ reset, rs = steps spill reset ∧ Chosen out spill hidden reset ∧ Voted out policy vote reset b := by
  obtain ⟨a,t,len,rfl,h⟩ := resumed path
  let reset := ((bits P n hidden vote).reset (hello :: a)).value
  obtain ⟨rfl,size,result⟩ := h
  refine ⟨reset,rfl,branch hidden hit len (hello := hello) rfl,
    picked hit ?_ result⟩
  exact (List.length_append).trans (congrArg₂ Nat.add len size)

private theorem extract {t : Trace 2} {hidden : Bool} {hello : Response (User 2) P (n+1)}
    {vote : Bool → Bool → Bool}
    (path : Walk ((actor spill (bits P n hidden vote)).player 31 hello) rs ys b)
    (hit : List.Forall₂ (Reflects out policy) (Receipt.list none ∅ 0 rs) ys)
    (eq : Public.visible t = {Eval.run none rs with guess := b}) :
    ∃ reset, t.log = (sample spill reset).log ∧
      Chosen out spill hidden reset ∧ Voted out policy vote reset t.guess := by
  obtain ⟨reset,seq,chosen,voted⟩ := recorded path hit
  have logEq := congrArg Transcript.log eq
  rw [seq] at logEq
  have guessEq : t.guess = b := congrArg Transcript.guess eq
  exact ⟨reset,logEq,chosen,guessEq.symm ▸ voted⟩

private theorem accept_iff {t : Trace 2} {g : Bool}
    (ok : BeePred (Public.visible t).dag 1 (Public.visible t).log) (eq : t.guess = g) :
    Game.Accept 1 true t ↔ g = true := by
  rw [Game.Accept,eq]
  exact and_iff_right ok

variable (spill hidden : Bool) (vote : Bool → Bool → Bool)
    (D : Data (User 2) Ω P (n+1)) (f : Transform Ω (n+1)) (x : Ω)
    (y : Nat → Bits (n+1))

local notation "val" => fun p : Public.Root (User 2) P ↦ f x p.op (D.rootOutput x p)

theorem actual (k : Nat) (w : Nat → Bool) :
    let t := (D.derived f).game.run ((actor spill (bits P n hidden vote)).player 31) k w (x,y)
    ∃ reset, t.log = (sample spill reset).log ∧
      Chosen val spill hidden reset ∧ Voted val (Controller.schedule w y) vote reset t.guess := by
  intro t
  obtain ⟨rs,ys,b,path,hit,eq⟩ := Receipt.run D f k x y w ((actor spill (bits P n hidden vote)).player 31)
  exact extract path hit eq

theorem ideal (k : Nat) :
    ((D.derived f).game.run ((actor spill (bits P n hidden vote)).player 31) k (fun _ ↦ false) (x,y)).guess = vote (y 0 0) (y 1 0) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq⟩ := actual spill hidden vote D f x y k (fun _ ↦ false)
  exact eq

theorem ideal_accept :
    Game.Accept 1 true ((D.derived f).game.run ((actor spill (bits P n hidden vote)).player 31) 1 (fun _ ↦ false) (x,y)) ↔
      vote (y 0 0) (y 1 0) = true := by
  exact accept_iff (bit_reached spill hidden vote D f x y (fun _ ↦ false)).1
    (ideal spill hidden vote D f x y 1)

end Switch

end Check

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
