module

public import Proofs.BeeKEM.PPT.Frontier.RecordBook

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels Layers

namespace Catalogue

variable {M Q L R : Nat}

def appendGroups (F : Groups M Q L) (H : Groups M Q R) : Groups M Q (L+R) where
  part i x := Fin.castAdd R (F.part i x)
  profile a := Sum.elim F.profile H.profile (finSumFinEquiv.symm a)

theorem available_append (h k : Nat) (F : Groups M Q L) (H : Groups M Q R)
    (x : Transcript (User M)) :
    available h k (appendGroups F H) x ↔ available h k F x ∨ available h k H x := by
  constructor
  · rintro ⟨a,ok⟩
    refine Fin.addCases (m := L) (n := R) ?_ ?_ a ok
    · intro i hi
      exact Or.inl ⟨i, by simpa only [appendGroups, finSumFinEquiv_symm_apply_castAdd,
        Sum.elim_inl] using hi⟩
    · intro i hi
      exact Or.inr ⟨i, by simpa only [appendGroups, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr] using hi⟩
  · rintro (⟨i,hi⟩ | ⟨i,hi⟩)
    · exact ⟨Fin.castAdd R i, by simpa only [appendGroups, finSumFinEquiv_symm_apply_castAdd,
        Sum.elim_inl] using hi⟩
    · exact ⟨Fin.natAdd L i, by simpa only [appendGroups, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inr] using hi⟩

variable {m q r : Nat → Nat} {C B : Criteria m q r}

def unionPlan (F : Catalogue C) (H : Catalogue B) :
    Layers.Plans m q (Varying.height q) (fun z ↦ F.size z + H.size z) r :=
  fun z k ↦ {
    groups a i := appendGroups ((F.plan z k).groups a i) ((H.plan z k).groups a i)
    classify a i := {
      run j x :=
        let pick := ((F.plan z k).classify a i).run j x
        ⟨Fin.castAdd (H.size z) pick.value,pick.steps+1⟩
      correct j x := congrArg (Fin.castAdd (H.size z)) (((F.plan z k).classify a i).correct j x)
    }
    deep := by
      intro a i j
      refine Fin.addCases (m := F.size z) (n := H.size z) ?_ ?_ j
      · intro b
        simpa only [appendGroups, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
          using (F.plan z k).deep a i b
      · intro b
        simpa only [appendGroups, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
          using (H.plan z k).deep a i b
  }

def union (F : Catalogue C) (H : Catalogue B) : Catalogue (either C B) where
  size z := F.size z + H.size z
  plan := F.unionPlan H
  print := {
    rows := unary_add' F.print.rows H.print.rows
    entry x :=
      let n := F.size x.1.1.1.1
      if x.2 < n then F.print.entry x else H.print.entry (x.1,x.2-n)
    fast := by
      have c := ComputableInPolyTime.fst cardEncoding encUnary
      have a := ComputableInPolyTime.snd cardEncoding encUnary
      have n := F.print.rows.comp c.fst'.fst'.fst'
      exact (unary_lt' a n).ite_decide F.print.fast
        (H.print.fast.comp (c.prod (unary_sub' a n)))
    correct t a := by
      refine Fin.addCases (m := F.size t.z) (n := H.size t.z) ?_ ?_ a
      · intro i
        simp only [unionPlan, appendGroups, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
        split
        · exact F.print.correct t i
        · rename_i miss
          exact (miss i.isLt).elim
      · intro i
        have notLeft : ¬ F.size t.z + i.val < F.size t.z := Nat.not_lt_of_le (Nat.le_add_right _ _)
        simpa only [unionPlan, appendGroups, card, Fin.val_natAdd, ite_eq_right notLeft,
          Nat.add_sub_cancel_left, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
          using H.print.correct t i
    pick := F.print.pick
    time := F.print.time
    value t x hx := F.print.value t x hx
  }
  correct z k pos le a i x :=
    (available_append _ _ _ _ x).trans
      (or_congr (F.correct z k pos le a i x) (H.correct z k pos le a i x))

end Catalogue

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
