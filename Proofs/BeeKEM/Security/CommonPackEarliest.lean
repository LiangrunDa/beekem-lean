module

public import Proofs.BeeKEM.Security.CommonPackVector

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.RowPlan

variable {m q B : Nat} (D : RowPlan m q B) (pos : 0 < B)
    (k : Nat) (use : Access m)

def menu (t : Transcript (User m)) : Menu m q B :=
  ⟨fun i ↦ D.selected i t,⟨0,pos⟩⟩

def first (t : Transcript (User m)) : Fin B :=
  (D.menu pos t).pick k use t

def earliest : Design m q k (B*2^(q+1)) 1 := D.one k use (D.first pos k use)

theorem earliest_iff (t : Transcript (User m)) :
    (D.earliest pos k use).ok t = true ↔
      ∃ i, ValidMask use k t (D.selected i t) :=
  (D.menu pos t).chosen_iff k use t

theorem earliest_sound : Sound (D.earliest pos k use) (fun a c ↦ use a c = true) :=
  D.one_sound k use _

theorem choose_iff (t : Transcript (User m)) (r : Fin (B*2^(q+1))) :
    (D.earliest pos k use).choose t r = true ↔ r = D.label (D.first pos k use t) t :=
  D.one_iff k use _ t r

theorem first_valid (t : Transcript (User m))
    (any : ∃ i, ValidMask use k t (D.selected i t)) :
    ValidMask use k t (D.selected (D.first pos k use t) t) :=
  (fits_iff ..).mp ((D.earliest_iff pos k use t).mpr any)

theorem first_le (t : Transcript (User m)) {i : Fin B}
    (yes : ValidMask use k t (D.selected i t)) : D.first pos k use t ≤ i := by
  let p : Fin B → Bool := fun u ↦ fits use k t (D.selected u t)
  have hit : p i = true := (fits_iff ..).mpr yes
  have lt : (List.finRange B).findIdx p < (List.finRange B).length :=
    List.findIdx_lt_length_of_exists ⟨i,List.mem_finRange _,hit⟩
  change ((List.finRange B).find? p).getD ⟨0,pos⟩ ≤ i
  rw [List.find?_eq_getElem?_findIdx,List.getElem?_eq_getElem lt,Option.getD_some,
    List.getElem_finRange,Fin.le_def]
  change (List.finRange B).findIdx p ≤ i.val
  apply Nat.le_of_not_gt
  intro before
  have no := List.not_of_lt_findIdx before
  rw [List.getElem_finRange] at no
  exact Bool.false_ne_true (no.symm.trans hit)

theorem first_eq (t : Transcript (User m)) {i : Fin B}
    (yes : ValidMask use k t (D.selected i t))
    (no : ∀ l < i, ¬ ValidMask use k t (D.selected l t)) : D.first pos k use t = i :=
  le_antisymm (D.first_le pos k use t yes) (le_of_not_gt fun lt ↦
    no _ lt (D.first_valid pos k use t ⟨i,yes⟩))

theorem cell_earliest (t : Transcript (User m)) (r : Fin (B*2^(q+1))) :
    (cell (D.earliest pos k use) r).Accept t ↔
      Game.Accept k true t ∧ (∃ i, ValidMask use k t (D.selected i t)) ∧
        r = D.label (D.first pos k use t) t := by
  rw [cell_iff,earliest_iff,choose_iff,and_assoc]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.RowPlan
