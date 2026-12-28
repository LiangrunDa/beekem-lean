module

public import Proofs.BeeKEM.Security.FrontierTraffic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Online TracePlan Accounting

variable {m q k : Nat} {i : Slot q} {t : Transcript (User m)}

private theorem leaks_delivery {U : Type} (qs : List (Query U)) :
    (Scan.leaks qs).length + qs.countP delivery ≤ qs.countP readOnly := by
  unfold Scan.leaks
  induction qs with
  | nil => exact le_rfl
  | cons r qs ih =>
    cases r <;> simp only [List.filterMap_cons,List.countP_cons,delivery,readOnly,
      Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;> omega

theorem blocked_reads (hit : Screen.Accept k i.val t) :
    (LeafChoice.blocked k t).card + t.log.countP delivery + 1 ≤ t.log.countP readOnly := by
  have few : (LeafChoice.blocked k t).card ≤ (Scan.leaks t.log).length := by
    apply (card_le_card (LeafChoice.blocked_subset k t)).trans
    unfold LeafChoice.exposed
    apply (List.toFinset_card_le _).trans
    rw [List.length_map]
  obtain ⟨_,_,ask⟩ := hit.2.1
  obtain ⟨left,right,eq⟩ := List.append_of_mem ask
  have first := leaks_delivery left
  have last := leaks_delivery right
  simp only [eq,Scan.leaks,List.filterMap_append,List.filterMap_cons,List.length_append,
    List.countP_append,List.countP_cons,delivery,readOnly,Bool.false_eq_true,ite_false,ite_true]
    at few first last ⊢
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
