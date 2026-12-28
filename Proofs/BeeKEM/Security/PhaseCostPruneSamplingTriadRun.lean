module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingTriad

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad

open IdealSecret Wide SingleChallenge
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer ConcurrentPair)
open Growing Live.Wave Wide.Select.Common.Pack
open LocalCycles
open LocalCycles.Meter (Program)
open Cost (Tick)
open HeldOut (Trace)

variable {P : Suite} {n d j r k : Nat}

variable {c : Nat} {h : Public.Group Member P} {C : Member → Nat}
    {used : Finset (Member × Nat)} {msg : Observe P (n+1) 2}

def Aligned (w : Nat → Bool) (ys : Nat → Bits (n+1)) (v : Nat → Bool) : Prop :=
  ∀ i, w i = false → v i = ys i 0

theorem Aligned.update {w v : Nat → Bool} {ys : Nat → Bits (n+1)}
    {b : Bool} (ok : Aligned w ys v) (now : w j = false → b = ys j 0) :
    Aligned w ys (Function.update v j b) := by
  intro i ideal
  by_cases same : i = j
  · subst i
    rw [Function.update_self,now ideal]
  rw [Function.update_of_ne same]
  exact ok _ ideal

section

variable (I : Public.Inputs Member P) (k : Nat) (out : Public.Root Member P → Bits (n+1))
    (ys : Nat → Bits (n+1)) (w : Nat → Bool) (r : Nat)

theorem walk_path (d : Nat) (start : LocalCycles.Ready people c C h used)
    (first recent : Bool) (seen : observe msg = ⟨j+1,first,recent⟩)
    (now : w j = false → recent = ys j 0) :
    ∃ v, Aligned w ys v ∧ v j = recent ∧ ∀ branch,
      Phase.trace I out ys w k (j+1) (some h,used)
          (walk r decideUser (judge branch) d C msg) =
        Phase.trace I out ys w k (j+1) (some h,used)
          (perform (fun _ ↦ .stop (vote branch first (v (j+d))))
            (tasks r C (route v j d)) msg) := by
  induction d generalizing h C used j msg recent with
  | zero =>
    let v := fun i ↦ ys i 0
    have ok : Aligned w ys v := fun _ _ ↦ rfl
    refine ⟨Function.update v j recent,ok.update now,Function.update_self ..,?_⟩
    intro branch
    simp only [walk,judge,seen,Nat.add_zero,Function.update_self,route,tasks,perform]
  | succ d ih =>
    let a := next j recent
    have mem : a ∈ people := everyone a
    let step := runStep I k r start mem
    let tail := responses I k out ys w (some h,used) (j+1) (LocalCycles.batch a (C a) r)
    let b := if w (j+1) then out (Round.address (rotate I h a r) a) else ys (j+1)
    have single : LocalCycles.received tail = [b] := block_reply I k out ys w start mem _ _
    have newSeen : observe (msg ++ tail) = ⟨j+1+1,first,b 0⟩ := by
      rw [append single,seen]
      rfl
    obtain ⟨v,valid,_,eq⟩ := ih (j := j+1) (start.step mem I r) _ newSeen
      (by intro real; simp [b,real])
    refine ⟨Function.update v j recent,valid.update now,Function.update_self ..,?_⟩
    intro branch
    rw [walk,route,tasks,perform_append]
    have user : (decideUser msg).val = a := by rw [decideUser,seen]; rfl
    simp only [user,Function.update_self,previous v recent j (Nat.lt_succ_self j),
      Function.update_of_ne (by omega : j+(d+1) ≠ j)]
    rw [perform_trace,perform_trace,step.state,step.log,row_count]
    apply congrArg
    rw [show j+(d+1) = j+1+d by omega]
    exact eq branch

theorem trace_path (d : Nat) :
    ∃ v, Aligned w ys v ∧ ∀ branch,
      Phase.trace I out ys w k 0 (none,∅)
          ((dispatch P n r d branch).player (.inl (.ready I.initial))) =
        Phase.trace I out ys w k 0 (none,∅)
          (LocalCycles.player 0 1 [2] r (route v 0 (d+6))
            (fun _ ↦ vote branch (v 0) (v (d+6))) (.inl (.ready I.initial))) := by
  obtain ⟨h,used,done,ready,_⟩ := beginRun I k
    (show ([0,1,2] : List Member).Nodup from distinct)
  obtain ⟨p,reply⟩ := common_reply I k out ys w (show ([0,1,2] : List Member).Nodup from distinct)
  let msg : Observe P (n+1) 2 := [.inl (.ready I.initial)] ++
    responses I k out ys w (none,∅) 0 (start 0 1 [2])
  let b := if w 0 then out p else ys 0
  have seen : observe msg = ⟨1,b 0,b 0⟩ := by
    rw [show msg = _ from rfl,append reply]
    rfl
  obtain ⟨v,ok,initial,same⟩ := walk_path I k out ys w r (d+6) (j := 0) ready (b 0) (b 0)
    seen (by intro ideal; simp [b,ideal])
  refine ⟨v,ok,fun branch ↦ ?_⟩
  rw [dispatch_player]
  unfold adaptive LocalCycles.player Growing.play LocalCycles.requests
  rw [perform_append,perform_trace,perform_trace,done.log,
    start_count (show ([0,1,2] : List Member).Nodup from distinct),done.state]
  apply congrArg
  specialize same branch
  rw [Nat.zero_add (d+6),←initial] at same
  exact same

end

variable {Ω : Type} (D : Data Member Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

def play (branch : Option Bool) (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :=
  (D.derived f).game.run (dispatch P n r d branch).player k w ω

private theorem same_visible {T V : Trace 2} {work : List Member} {b : Bool}
    (eq : Public.visible T = Public.visible V)
    (run : Reached 0 1 [2] r work V) (guess : V.guess = b) :
    Reached 0 1 [2] r work T ∧ T.guess = b := by
  change Reached 0 1 [2] r work (Public.visible T) ∧ (Public.visible T).guess = b
  rw [eq]
  exact ⟨run,guess⟩

private theorem realize (w : Nat → Bool) (ω : Coins Ω (Bits (n+1)))
    (A B : Wide.Player P (n+1) 2)
    (eq : Phase.trace (D.publicInputs ω.1) (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p))
        ω.2 w k 0 (none,∅) (A (.inl (.ready (D.publicInputs ω.1).initial))) =
      Phase.trace (D.publicInputs ω.1) (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p))
        ω.2 w k 0 (none,∅) (B (.inl (.ready (D.publicInputs ω.1).initial)))) :
    Public.visible ((D.derived f).game.run A k w ω) =
      Public.visible ((D.derived f).game.run B k w ω) :=
  (trace_eq D f A ω.1 ω.2 w k).symm.trans (eq.trans (trace_eq D f B ω.1 ω.2 w k))

private theorem linear (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) (work : List Member) (b : Bool)
    {a t : Member} {xs : List Member} (good : (a :: t :: xs).Nodup)
    (users : work ⊆ a :: t :: xs) :
    let T := (D.derived f).game.run (LocalCycles.player a t xs r work (fun _ ↦ b)) k w ω
    Reached a t xs r work T ∧ T.guess = b := by
  let g : Round.Judge Member P (n+1) := fun _ ↦ b
  refine ⟨reached D f k w ω g good users _,?_⟩
  obtain ⟨_,_,_,done,_⟩ := LocalCycles.run (D.publicInputs ω.1) k r good users
  exact congrArg Transcript.guess (done.derived ω.2 w D f ω.1 g)

theorem path (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    ∃ v, Aligned w ω.2 v ∧ ∀ branch,
      let T := play D f k r d branch w ω
      Reached 0 1 [2] r (route v 0 (d+6)) T ∧
      T.guess = vote branch (v 0) (v (d+6)) := by
  obtain ⟨v,aligned,same⟩ := trace_path (D.publicInputs ω.1) k
    (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) ω.2 w r d
  refine ⟨v,aligned,fun branch ↦ ?_⟩
  let b := vote branch (v 0) (v (d+6))
  let work := route v 0 (d+6)
  let A := (dispatch P n r d branch).player
  let B : Wide.Player P (n+1) 2 := LocalCycles.player 0 1 [2] r work (fun _ ↦ b)
  have eq := realize D f k w ω A B (same branch)
  have result := linear D f k r w ω work b (a := 0) (t := 1) (xs := [2])
    distinct (fun a _ ↦ everyone a)
  exact same_visible _ eq result.1 result.2

structure Parallel (k r d : Nat) (T : Trace 2) : Prop where
  roster : addCount T.log = 2
  exposures : (names T).length = d+6
  reads : challengeCount T.log = d+7
  safe : BeePred T.dag k T.log ↔ 0 < k ∧ k ≤ r
  together : ∀ a b : Member, a ≠ b → ConcurrentPair T a b

theorem parallel (branch : Option Bool) (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    Parallel k r d (play D f k r d branch w ω) := by
  obtain ⟨v,_,steps⟩ := path D f k r d w ω
  have hit := (steps branch).1
  refine ⟨?_,by rw [hit.names_eq,length_route],by rw [hit.count,length_route],?_,
    fun a b ne ↦ hit.together (contains _ _ a) (contains _ _ b) ne⟩
  · obtain ⟨_,_,log,_⟩ := hit
    rw [log,Roster.adds_history]
    rfl
  rw [hit.safe_iff,←List.length_eq_zero_iff,length_route]
  simp

theorem ideal (branch : Option Bool) (ω : Coins Ω (Bits (n+1))) :
    Game.Accept k true (play D f k r d branch (fun _ ↦ false) ω) ↔
      (0 < k ∧ k ≤ r) ∧ vote branch (ω.2 0 0) (ω.2 (d+6) 0) = true := by
  obtain ⟨v,aligned,steps⟩ := path D f k r d (fun _ ↦ false) ω
  rw [Game.Accept,(parallel D f k r d branch _ ω).safe,(steps branch).2,aligned _ rfl,
    aligned _ rfl]

def Branch (k r d : Nat) (b : Bool) (T : Trace 2) : Prop :=
  Parallel k r d T ∧ Game.Accept k true T ∧ (names T).head? = some (alternate b)

theorem split_score (b : Bool) (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    Game.Accept k true (play D f k r d (some b) w ω) ↔
      Branch k r d b (play D f k r d none w ω) := by
  obtain ⟨v,_,steps⟩ := path D f k r d w ω
  rw [Branch,and_iff_right (parallel D f k r d none w ω),Game.Accept,Game.Accept,
    (parallel D f k r d (some b) w ω).safe,(parallel D f k r d none w ω).safe,
    (steps (some b)).2,(steps none).2,(steps none).1.names_eq,layout]
  cases b <;> cases h : v 0 <;> simp [alternate,vote,and_assoc]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad
