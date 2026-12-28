module

public import Proofs.BeeKEM.PPT.Frontier.LearnMask

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {M Q h k : Nat}

def choose (_hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (v : Bool) : Mask M Q :=
  if v then FairRows.flags M Q fun j ↦ Ranking.needed M Q h i.val (reportCode Q x) j.val
  else allowed Q k x

def chooseCode (M Q h k i : Nat) (tr : Word) (v : Bool) : MaskCode :=
  if v then Inspect.flatMask M Q (Ranking.needed M Q h i tr) else allowedCode M Q k tr

@[fun_prop] theorem choose_time {A : Type} {enc : A ↪ Word}
    {M Q h k i : A → Nat} {tr : A → Word} {v : A → Bool}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ht : ComputableInPolyTime tr enc encBits)
    (hv : ComputableInPolyTime v enc encBool) :
    ComputableInPolyTime (fun y ↦ chooseCode (M y) (Q y) (h y) (k y) (i y) (tr y) (v y))
      enc maskEncoding := by
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have bit := Ranking.needed_time (hm.comp a) (hq.comp a) (hh.comp a) (hi.comp a) (ht.comp a) j
  exact hv.ite (Inspect.flatMask_time hm hq bit) (allowed_time hm hq hk ht)

theorem choose_value (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (x : Transcript (User M))
    (v : Bool) :
    chooseCode M Q h k i.val (reportCode Q x) v = maskBits (choose hh k i x v) := by
  cases v
  · exact allowed_value Q k x
  · exact Inspect.flatMask_value M Q (Ranking.needed M Q h i.val (reportCode Q x))

variable {hh : 0 < h} {i : Wide.Slot Q} {x y : Transcript (User M)}

theorem choose_min (run : Replay.RealLog Q hh k x) (hit : Screen.Accept k i.val x) :
    choose hh k i x true = (TracePlan.required hh i x).leaves := by
  have coord (c : Neighborhood.Coord M Q) :
      Ranking.needed M Q h i.val (reportCode Q x) (finSumFinEquiv c).val =
        Neighborhood.value (TracePlan.required hh i x).leaves c :=
    Bool.eq_iff_iff.mpr
      ((Ranking.needed_iff hh k i x (Ranking.dag_bound run) run hit c).trans TracePlan.mem_chosen)
  exact congrArg₂ Mask.mk (funext fun b ↦ coord (.inl b)) (funext fun j ↦ coord (.inr j))

theorem choose_covers (runX : Replay.RealLog Q hh k x) (hitX : Screen.Accept k i.val x)
    (fullX : Online.Cuts.Full hh k i x)
    (runY : Replay.RealLog Q hh k y) (hitY : Screen.Accept k i.val y)
    (same : allowed Q k x = allowed Q k y ∨
      (TracePlan.required hh i x).leaves = (TracePlan.required hh i y).leaves) :
    ∃ v, Online.Covers (choose hh k i y v) hh k i x := by
  rcases same with eq | eq
  · exact ⟨false, (allowed_covers_of_eq runX hitX eq).mpr fullX⟩
  refine ⟨true, ?_⟩
  rw [choose_min runY hitY, ← eq]
  exact ⟨((TracePlan.full_iff hh).mp fullX).2, fun _ ↦ id, fun _ ↦ id⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
