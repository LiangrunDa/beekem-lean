module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryChoiceCode
public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryReplies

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

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

namespace Choice

open Live.Wave
open Growing.RepeatedRecovery.Broadcast.CommonRound
open Wide.Select.Meter (Actor)
open Private (Original Tagged RawFast FlexFast DrawCode rawPlayer flexPlayer count)

open Check.Receipt (Walk Reflects)
open Check.Switch (first_steps)

variable {P : Suite} {Ω : Type} {n : Nat}
    {out : Public.Root (User 2) P → Bits (n+1)}
    {policy : ReadTree.Policy (Bits (n+1))} {I : Public.Inputs (User 2) P}
    {k : Nat} {rs : List (Request (User 2))} {b flip again : Bool} {vote : Vote}
    {hello : Response (User 2) P (n+1)} {ys : History P n}

def prefixBit (out : Public.Root (User 2) P → Bits (n+1)) (I : Public.Inputs (User 2) P)
    (k : Nat) : Bool :=
  (Check.Switch.first (Replies.answers out (fun _ _ v ↦ v) I k (none,∅) 0 start) 17 false).value

theorem first_reply (again : Bool) :
    let all := Replies.answers out policy I k (none,∅) 0 (requests again)
    ∃ p : Public.Root (User 2) P, p.author = 0 ∧ p.op = 6 ∧
      all[17]? = some (.inr (some (out p))) ∧ prefixBit out I k = out p 0 := by
  have ok : ∀ r ∈ start, Request.cost r = 0 := by decide +kernel
  obtain ⟨p,a,u,shown⟩ := Check.Receipt.disclosed
    (Replies.reflect out policy I k (none,∅) 0 (requests again)) (replies again).1
  refine ⟨p,a,u,shown,?_⟩
  rw [prefixBit,← Replies.start out policy I k _ _ _ start (finish again) ok]
  have room : 17 < start.length := by decide
  unfold requests at shown
  simp only [Check.Switch.first,List.getElem?_take,ite_eq_left room,shown]

theorem compiled (flip : Bool) (vote : Vote) :
    (Machine.code (code flip vote P n)).player 53 =
      fun hello ↦ perform (Machine.finish (code flip vote P n)) start [hello] :=
  Machine.compiled _ (cap := 35) (extra flip vote) le_rfl

theorem branch (path : Walk ((Machine.code (code flip vote P n)).player 53 hello) rs
    (Replies.answers out policy I k (none,∅) 0 rs) b) :
    let branch := flip != prefixBit out I k
    rs = requests branch ∧
      b = ((code flip vote P n).test
        (hello :: Replies.answers out policy I k (none,∅) 0 rs)).value := by
  rw [compiled] at path
  obtain ⟨a,rest,t,rfl,eq,len,tail⟩ := path.performed
  let turn := (select flip (hello :: a)).value
  obtain ⟨rfl,_,final⟩ := Check.Receipt.Walk.last (front := finish turn) (hist := hello :: a)
    (judge := fun hs ↦ ((code flip vote P n).test hs).value) tail
  obtain ⟨p,_,_,reply,bit⟩ := first_reply (out := out) (policy := policy) (I := I) (k := k) turn
  change Replies.answers out policy I k (none,∅) 0 (requests turn) = a ++ t at eq
  have l : 17 < a.length := by rw [len]; decide
  rw [eq,List.getElem?_append_left l] at reply
  have same : turn = (flip != prefixBit out I k) := by
    simp only [turn,select,Check.Switch.first,List.getElem?_cons_succ,reply,bit]
  refine ⟨congrArg requests same,?_⟩
  rw [show start ++ finish turn = requests turn from rfl,eq]
  exact final

def Voted (out : Public.Root (User 2) P → Bits (n+1)) (policy : ReadTree.Policy (Bits (n+1)))
    (vote : Vote) (again b : Bool) : Prop :=
  let d := first again
  ∃ a c e : Public.Root (User 2) P,
    a.author = 0 ∧ a.op = d ∧ c.author = 1 ∧ c.op = d+1 ∧ e.author = 2 ∧ e.op = d+2 ∧
    b = vote again ((policy (d-1) 0 (out a)) 0) ((policy d 1 (out c)) 0)
      ((policy (d+1) 2 (out e)) 0)

theorem voted
    (same : again = (flip != prefixBit out I k))
    (guess : b = ((code flip vote P n).test
      (hello :: Replies.answers out policy I k (none,∅) 0 (requests again))).value) :
    Voted out policy vote again b := by
  have all := Replies.reflect out policy I k (none,∅) 0 (requests again)
  obtain ⟨_,f,g,h⟩ := replies again
  obtain ⟨p,_,_,reply,bit⟩ := first_reply (out := out) (policy := policy) (I := I) (k := k) again
  obtain ⟨a,ha,ua,va⟩ := Check.Receipt.challenged all f
  obtain ⟨c,hc,uc,vc⟩ := Check.Receipt.challenged all g
  obtain ⟨e,he,ue,ve⟩ := Check.Receipt.challenged all h
  refine ⟨a,c,e,ha,ua,hc,uc,he,ue,guess.trans ?_⟩
  have chosen : (select flip
      (hello :: Replies.answers out policy I k (none,∅) 0 (requests again))).value = again := by
    rw [bit] at same
    simpa only [select,Check.Switch.first,List.getElem?_cons_succ,reply] using same.symm
  simp only [code,chosen,Check.Switch.first,List.getElem?_cons_succ,va,vc,ve,
    Nat.add_sub_cancel,show first again + 2 - 1 = first again + 1 from rfl]

private theorem extract {t : Trace 2}
    (walk : Walk ((Machine.code (code flip vote P n)).player 53 hello) rs
      (Replies.answers out policy I k (none,∅) 0 rs) b)
    (eq : Public.visible t = {Check.Eval.run none rs with guess := b}) :
    let again := flip != prefixBit out I k
    Public.visible t = {sample again with guess := t.guess} ∧
      Voted out policy vote again t.guess := by
  intro again
  obtain ⟨same,result⟩ := branch walk
  have guess : t.guess = b := congrArg Transcript.guess eq
  rw [same] at result eq
  refine ⟨?_,?_⟩
  · rw [sample,Quick.run_eq,guess]
    exact eq
  rw [guess]
  exact voted (again := again) rfl result

variable (flip : Bool) (vote : Vote) (D : Data (User 2) Ω P (n+1)) (f : Transform Ω (n+1))
    (x : Ω) (y : Nat → Bits (n+1))

def signal (k : Nat) :=
  prefixBit (fun p ↦ f x p.op (D.rootOutput x p)) (D.publicInputs x) k

local notation "A" => Actor.player (Machine.code (code flip vote P n)) 53

theorem actual (k : Nat) (w : Nat → Bool) :
    let t := (D.derived f).game.run A k w (x,y)
    let again := flip != signal D f x k
    let out := fun p : Public.Root (User 2) P ↦ f x p.op (D.rootOutput x p)
    (∃ p : Public.Root (User 2) P, p.author = 0 ∧ p.op = 6 ∧ signal D f x k = out p 0) ∧
      Public.visible t = {sample again with guess := t.guess} ∧
      Voted out (Controller.schedule w y) vote again t.guess := by
  intro t again out
  obtain ⟨rs,b,walk,eq⟩ := Replies.run D f k x y w A
  obtain ⟨p,ha,hd,_,seen⟩ := first_reply (out := out) (policy := Controller.schedule w y)
    (I := D.publicInputs x) (k := k) again
  exact ⟨⟨p,ha,hd,seen⟩,extract walk eq⟩

private theorem transfer {t u : Trace 2}
    (eq : Public.visible t = {u with guess := t.guess})
    (ok : Game.Accept 1 true u) :
    BeePred t.dag 1 t.log := by
  have h : BeePred (Public.visible t).dag 1 (Public.visible t).log := by
    rw [eq]
    exact ok.1
  exact h

private theorem yes {t : Trace 2} {choice : Bool}
    (eq : Public.visible t = {sample choice with guess := t.guess})
    (v : Voted out (Controller.schedule (fun _ ↦ false) y) vote choice t.guess) :
    Game.Accept 1 true t ↔ vote choice (y 0 0) (y 1 0) (y 2 0) = true := by
  have good := transfer (u := sample choice) eq (accepted choice)
  obtain ⟨_,_,_,_,_,_,_,_,_,choice_eq⟩ := v
  rw [Game.Accept,choice_eq]
  exact and_iff_right good

theorem ideal_accept :
    Game.Accept 1 true ((D.derived f).game.run A 1 (fun _ ↦ false) (x,y)) ↔
      vote (flip != signal D f x 1) (y 0 0) (y 1 0) (y 2 0) = true := by
  obtain ⟨_,eq,v⟩ := actual flip vote D f x y 1 (fun _ ↦ false)
  exact yes vote y eq v

end Choice

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
