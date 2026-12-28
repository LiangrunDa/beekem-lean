module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCuts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

def Full (_ : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  (Evidence.byLog q h k t).optimal.keep i = h

theorem full_of_cover {F : Mask m q} (run : Replay.RealLog q hh k t)
    (hit : Screen.Accept k i.val t) (ok : Covers F hh k i t) : Full hh k i t :=
  (exists_cover hh (run.ready hit)).mp ⟨F,ok⟩

theorem Full.initial_clear (ok : Full hh k i t) :
    Disjoint (initial hh i t) (blocked k t) := by
  have free := (TracePlan.full_iff hh).mp ok
  have yes := Labeling.wallet_iff_permitted.mp free.2
  refine disjoint_left.mpr fun b mem bad ↦ ?_
  have eq := yes (.inl b) (mem_chosen.mp (mem_toLeft.mp mem))
  exact Bool.noConfusion (eq.symm.trans ((LeafChoice.mem_blocked (q := q) (h := h)).mp bad))

theorem Full.row_clear (ok : Full hh k i t) :
    Disjoint (old hh i t) (held k i t) := by
  have free := SharedRows.free_iff.mp ((TracePlan.full_iff hh).mp ok).2
  exact disjoint_left.mpr fun _ mem bad ↦ disjoint_left.mp free
    (mem_toRight.mp (mem_erase.mp mem).2) (mem_inter.mp (mem_toRight.mp bad)).2

theorem Full.permitted (ok : Full hh k i t) : Labeling.permitted k t (.inr i) = true := by
  have yes := Labeling.wallet_iff_permitted.mp ((TracePlan.full_iff hh).mp ok).2
  exact yes (.inr i) (decide_eq_true (show 0 < (required hh i t).keep i by
    rw [TracePlan.required_deep]; exact hh))

theorem covered_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Covers (mask i A J) hh k i t ↔
      Full hh k i t ∧ initial hh i t ⊆ A ∧ Disjoint A (blocked k t) ∧
        old hh i t ⊆ J ∧ Disjoint J (held k i t) := by
  constructor
  · intro yes
    obtain ⟨left,_,right⟩ := free_iff.mp yes.1
    obtain ⟨x,y⟩ := (contains_iff run hit.2.2).mp yes.2
    exact ⟨full_of_cover run hit yes,x,left,y,right⟩
  rintro ⟨full,x,left,y,right⟩
  exact ⟨free_iff.mpr ⟨left,full.permitted,right⟩,(contains_iff run hit.2.2).mpr ⟨x,y⟩⟩

theorem target_permitted (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Labeling.permitted k t (.inr i) = true := by
  rw [Labeling.permitted_row]
  intro b s leak seen up
  exact TracePlan.enough_row run.log.toActual hit leak
    (TracePlan.target_recent hit.2.2) seen up

theorem full_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    Full hh k i t ↔ Disjoint (initial hh i t) (blocked k t) ∧ Disjoint (old hh i t) (held k i t) := by
  refine ⟨fun ok ↦ ⟨ok.initial_clear,ok.row_clear⟩,fun ⟨left,right⟩ ↦ ?_⟩
  exact full_of_cover (F := mask i (initial hh i t) (old hh i t)) run hit
    ⟨free_iff.mpr ⟨left,target_permitted run hit,right⟩,(contains_iff run hit.2.2).mpr
      ⟨Subset.rfl,Subset.rfl⟩⟩

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
