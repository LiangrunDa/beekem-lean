module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide SingleChallenge
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer ConcurrentPair)
open Growing Live.Wave Wide.Select.Common.Pack
open Growing.All (People second guests covers)
open LocalCycles
open LocalCycles.Meter (Program)
open Cost (Tick)
open HeldOut (Trace)

variable {P : Suite} {m n d j r k : Nat}

variable {c : Nat} {h : Public.Group (People m) P} {C : People m → Nat}
    {used : Finset (People m × Nat)} {msg : Inbox P n m}

section

variable (I : Public.Inputs (People m) P) (k : Nat)
    (out : Public.Root (People m) P → Bits (n+1))
    (ys : Nat → Bits (n+1)) (w : Nat → Bool) (r : Nat)

theorem walk_path (d : Nat)
    (start : LocalCycles.Ready (0 :: second m :: guests m) c C h used)
    (room : 2*(m+2) ≤ j+d) (v : Nat → Bool) (ok : Matches msg v j)
    (align : Triad.Aligned w ys v) :
    ∃ u, Triad.Aligned w ys u ∧ (∀ i ≤ j, u i = v i) ∧ ∀ branch,
      Phase.trace I out ys w k (j+1) (some h,used)
          (walk r pick (judge branch) d C msg) =
        Phase.trace I out ys w k (j+1) (some h,used)
          (perform (fun _ ↦ .stop (vote branch u (j+d)))
            (tasks r C (route m u j d)) msg) := by
  induction d generalizing h C used j msg v with
  | zero =>
    refine ⟨v,align,fun _ _ ↦ rfl,fun branch ↦ ?_⟩
    simp only [walk,ok.answer room,route,List.ofFn_zero,tasks,perform,Nat.add_zero]
  | succ d ih =>
    let a : People m := select j (v j)
    have mem := Growing.All.covers a
    have step := runStep I k r start mem
    let tail := responses I k out ys w (some h,used) (j+1) (LocalCycles.batch a (C a) r)
    let b := if w (j+1) then out (Round.address (rotate I h a r) a) else ys (j+1)
    have single : LocalCycles.received tail = [b] := block_reply I k out ys w start mem _ _
    have ideal : w (j+1) = false → b 0 = ys (j+1) 0 := by intro ideal; simp [b,ideal]
    obtain ⟨u,aligned,held,same⟩ := ih (j := j+1) (start.step mem I r) (by omega) _
      (ok.append single) (align.update ideal)
    have old : ∀ i ≤ j, u i = v i := by
      intro i le
      rw [held i (by omega),Function.update_of_ne (by omega : i ≠ j+1)]
    refine ⟨u,aligned,old,fun branch ↦ ?_⟩
    rw [walk,route_cons,tasks,perform_append]
    simp only [ok.who,old j le_rfl]
    rw [perform_trace,perform_trace,step.state,step.log,row_count]
    apply congrArg
    rw [show j+(d+1) = j+1+d by omega]
    exact same branch

theorem trace_path (d : Nat) :
    ∃ v, Triad.Aligned w ys v ∧ ∀ branch,
      Phase.trace I out ys w k 0 (none,∅)
          ((dispatch P n m r d branch).player (.inl (.ready I.initial))) =
        Phase.trace I out ys w k 0 (none,∅)
          (LocalCycles.player 0 (second m) (guests m) r (route m v 0 (rounds m d))
            (fun _ ↦ vote branch v (rounds m d)) (.inl (.ready I.initial))) := by
  obtain ⟨h,used,done,ready,_⟩ := beginRun I k (Growing.All.distinct m)
  obtain ⟨p,reply⟩ := common_reply I k out ys w (Growing.All.distinct m)
  let msg : Inbox P n m := [.inl (.ready I.initial)] ++
    responses I k out ys w (none,∅) 0 (start 0 (second m) (guests m))
  let b := if w 0 then out p else ys 0
  let base := fun i ↦ ys i 0
  have align : Triad.Aligned w ys base := fun _ _ ↦ rfl
  have first : seen msg = [b 0] := by
    rw [seen,show msg = _ from rfl,LocalCycles.received,List.filterMap_append,
      ←LocalCycles.received,←LocalCycles.received,reply]
    rfl
  have match0 : Matches msg (Function.update base 0 (b 0)) 0 := by
    refine ⟨by rw [first]; rfl,fun i hi ↦ ?_⟩
    rw [Nat.eq_zero_of_le_zero hi,first,Function.update_self]
    rfl
  have now : w 0 = false → b 0 = ys 0 0 := by intro ideal; simp [b,ideal]
  obtain ⟨v,ok,_,same⟩ := walk_path I k out ys w r (rounds m d) (j := 0) ready
    (by unfold rounds; omega) _ match0 (align.update now)
  refine ⟨v,ok,fun branch ↦ ?_⟩
  rw [dispatch_player]
  unfold LocalCycles.adaptive LocalCycles.player Growing.play LocalCycles.requests
  rw [perform_append,perform_trace,perform_trace,done.log,start_count (Growing.All.distinct m),done.state]
  apply congrArg
  specialize same branch
  rw [Nat.zero_add (rounds m d)] at same
  exact same

end

variable {Ω : Type} (D : Data (People m) Ω P (n+1)) (f : Transform Ω (n+1)) (k r d : Nat)

def play (branch : Mark m) (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :=
  (D.derived f).game.run (dispatch P n m r d branch).player k w ω

private theorem linear (w : Nat → Bool) (ω : Coins Ω (Bits (n+1)))
    (work : List (People m)) (b : Bool) :
    let T := (D.derived f).game.run
      (LocalCycles.player 0 (second m) (guests m) r work (fun _ ↦ b)) k w ω
    Reached 0 (second m) (guests m) r work T ∧ T.guess = b := by
  let g : Round.Judge (People m) P (n+1) := fun _ ↦ b
  have members : work ⊆ 0 :: second m :: guests m := fun a _ ↦ Growing.All.covers a
  refine ⟨reached D f k w ω g (Growing.All.distinct m) members _,?_⟩
  obtain ⟨_,_,_,done,_⟩ := LocalCycles.run (D.publicInputs ω.1) k r (Growing.All.distinct m) members
  exact congrArg Transcript.guess (done.derived ω.2 w D f ω.1 g)

theorem path (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    ∃ v, Triad.Aligned w ω.2 v ∧ ∀ branch,
      let T := play D f k r d branch w ω
      Reached 0 (second m) (guests m) r (route m v 0 (rounds m d)) T ∧
      T.guess = vote branch v (rounds m d) := by
  obtain ⟨v,aligned,same⟩ := trace_path (D.publicInputs ω.1) k
    (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) ω.2 w r d
  refine ⟨v,aligned,fun branch ↦ ?_⟩
  let b := vote branch v (rounds m d)
  let work := route m v 0 (rounds m d)
  let A := (dispatch P n m r d branch).player
  let B : Wide.Player P (n+1) (m+1) := LocalCycles.player 0 (second m) (guests m) r work (fun _ ↦ b)
  have eq : Public.visible ((D.derived f).game.run A k w ω) =
      Public.visible ((D.derived f).game.run B k w ω) :=
    (trace_eq D f A ω.1 ω.2 w k).symm.trans ((same branch).trans (trace_eq D f B ω.1 ω.2 w k))
  change Reached 0 (second m) (guests m) r work
      (Public.visible ((D.derived f).game.run A k w ω)) ∧
    (Public.visible ((D.derived f).game.run A k w ω)).guess = b
  rw [eq]
  exact linear D f k r w ω work b

structure Parallel (k r d : Nat) (T : Trace (m+1)) : Prop where
  participants : addCount T.log = m+1
  exposures : (names T).length = rounds m d
  all : ∀ a : People m, a ∈ names T
  reads : challengeCount T.log = rounds m d + 1
  safe : BeePred T.dag k T.log ↔ 0 < k ∧ k ≤ r
  concurrent : ∀ a b : People m, a ≠ b → ConcurrentPair T a b

theorem parallel (branch : Mark m) (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    Parallel k r d (play D f k r d branch w ω) := by
  obtain ⟨v,_,steps⟩ := path D f k r d w ω
  have hit := (steps branch).1
  refine ⟨?_,by rw [hit.names_eq,length_route],?_,by rw [hit.count,length_route],?_,
    fun a b ne ↦ hit.together (contains _ a _) (contains _ b _) ne⟩
  · obtain ⟨_,_,log,_⟩ := hit
    rw [log,Roster.adds_history,Growing.All.size]
  · rw [hit.names_eq]
    exact fun a ↦ contains _ a _
  rw [hit.safe_iff,←List.length_eq_zero_iff,length_route]
  have nonzero : rounds m d ≠ 0 := by unfold rounds; omega
  simp [nonzero]

theorem ideal (branch : Mark m) (ω : Coins Ω (Bits (n+1))) :
    Game.Accept k true (play D f k r d branch (fun _ ↦ false) ω) ↔
      (0 < k ∧ k ≤ r) ∧ vote branch (fun i ↦ ω.2 i 0) (rounds m d) = true := by
  obtain ⟨v,aligned,steps⟩ := path D f k r d (fun _ ↦ false) ω
  have eq : v = (fun i ↦ ω.2 i 0) := funext fun i ↦ aligned i rfl
  rw [Game.Accept,(parallel D f k r d branch _ ω).safe,(steps branch).2,eq]

def Branch (k r d : Nat) (a : People m) (b : Bool) (T : Trace (m+1)) : Prop :=
  Parallel k r d T ∧ Game.Accept k true T ∧ (names T)[2*a.val]? = some (side a b)

theorem split_score (a : People m) (b : Bool) (w : Nat → Bool) (ω : Coins Ω (Bits (n+1))) :
    Game.Accept k true (play D f k r d (some (a,b)) w ω) ↔
      Branch k r d a b (play D f k r d none w ω) := by
  obtain ⟨v,_,steps⟩ := path D f k r d w ω
  rw [Branch,and_iff_right (parallel D f k r d none w ω),Game.Accept,Game.Accept,
    (parallel D f k r d (some (a,b)) w ω).safe,(parallel D f k r d none w ω).safe,
    (steps (some (a,b))).2,(steps none).2,(steps none).1.names_eq,position]
  simp only [vote,Option.some.injEq,(side_injective a).eq_iff,Bool.and_eq_true,beq_iff_eq]
  tauto

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
