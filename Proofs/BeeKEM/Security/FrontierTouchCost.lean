module

public import Proofs.BeeKEM.Security.FrontierTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan Accounting

variable {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}

theorem touched_delivery (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t) :
    (Cover.touched i t.log).card + t.log.countP delivery + 1 ≤ q := by
  have len : t.log.length ≤ q+1 := by
    cases run with
    | mk K e f x y w B limit _ _ =>
      exact limit.length ((generate m q h p K e).derived f).game k w (x,y)
  let qs := t.log.filter fun r ↦ ¬ delivery r
  have sub : Cover.touched i t.log ⊆ Cover.touched i qs := by
    intro a ha
    obtain ⟨r,mem,eq⟩ := (Cover.mem_touched ..).mp ha
    refine (Cover.mem_touched ..).mpr ⟨r,List.mem_filter.mpr ⟨mem,?_⟩,eq⟩
    cases r <;> first | rfl | contradiction
  obtain ⟨x,c,ask⟩ := hit.2.1
  obtain ⟨y,up⟩ := hit.2.2
  have count := Cover.count_marked i qs x y c (List.mem_filter.mpr ⟨ask,rfl⟩)
    (List.mem_filter.mpr ⟨up,rfl⟩)
  have total : t.log.length = t.log.countP delivery + qs.length := by
    rw [List.length_eq_countP_add_countP delivery,← List.countP_eq_length_filter]
  have bound := card_le_card sub
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
