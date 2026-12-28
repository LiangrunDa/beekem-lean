module

public import Proofs.BeeKEM.PPT.Frontier.RepeatFinal
public import Proofs.BeeKEM.Security.SelectLevelsFoldBallot
public import Proofs.BeeKEM.Security.SelectLevelsGrowValidity
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def depths (R : Profile M Q) : Word := arr fun i ↦ unaryWord (R.keep i)

def permits (M Q h : Nat) (w : MaskCode) (log msgs rows : Word) (i d : Nat) : Bool :=
  (decide (d = 0) || readBit w.2 i) &&
    Records.supports M Q h log msgs (w,writeTab (Q+1) rows i (unaryWord d)) i

def best (M Q h : Nat) (w : MaskCode) (log msgs rows : Word) (i : Nat) : Nat :=
  let options := (List.range (h+1)).filter (permits M Q h w log msgs rows i)
  options.getD (options.length-1) 0

theorem write_depths (R : Profile M Q) (i : Wide.Slot Q) (d : Nat) :
    writeTab (Q+1) (depths R) i.val (unaryWord d) = depths (Grow.change R i d) := by
  apply tab_eq
  intro j
  dsimp only [depths, Grow.change]
  rw [get_arr]
  by_cases eq : j = i
  · simp only [eq, ite_true, Function.update_self]
  · rw [ite_eq_right (Fin.val_injective.ne eq), Function.update_of_ne eq]

abbrev evidence (F : Mask M Q) (h : Nat) (t : Transcript (User M)) :=
  Online.fixed F (Evidence.byLog Q h 0 t)

theorem permits_iff (F : Mask M Q) (t : Transcript (User M)) (R : Profile M Q)
    (init : R.initial = F.initial) (i : Wide.Slot Q) (d : Nat) :
    permits M Q h (maskBits F) (logCode t.log) (Records.messages M Q h t.dag t.log (Q+1))
      (depths R) i.val d = true ↔ (evidence F h t).Allows i R d := by
  let V := Grow.change R i d
  have support : ∀ log msgs,
      Records.supports M Q h log msgs (maskBits F,depths V) i.val =
        Records.supports M Q h log msgs (profileCode V) i.val := by
    intro log msgs
    simp only [maskBits, profileCode, Profile.leaves, depths, V, Grow.change, init]
    rfl
  have eq : V.keep i = d := Function.update_self ..
  have flags : d = 0 ∨ F.row i = true ↔ (0 < d → F.row i = true) :=
    ⟨fun ok hd ↦ ok.resolve_left hd.ne',fun ok ↦ or_iff_not_imp_left.mpr
      (fun ne ↦ ok (Nat.pos_of_ne_zero ne))⟩
  have agree := Grow.agrees R i d h
  refine Iff.trans ?_ (show (evidence F h t).Allows i V d ↔ (evidence F h t).Allows i R d from
    ⟨fun ok ↦ ok.mono le_rfl agree.2 le_rfl, fun ok ↦ ok.mono le_rfl agree.1 le_rfl⟩)
  rw [permits, write_depths, support, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    maskBits, readBit_ofFn, flags, Records.supports_iff 0 t V i, eq]
  rfl

theorem best_value (F : Mask M Q) (t : Transcript (User M)) (R : Profile M Q)
    (init : R.initial = F.initial) (i : Wide.Slot Q) :
    best M Q h (maskBits F) (logCode t.log) (Records.messages M Q h t.dag t.log (Q+1))
      (depths R) i.val = (evidence F h t).limit i R := by
  let E := evidence F h t
  let p := permits M Q h (maskBits F) (logCode t.log) (Records.messages M Q h t.dag t.log (Q+1))
    (depths R) i.val
  have sorted := filter_sorted_view (Finset.range (h+1)) p (E.options i R) fun d ↦ by
    rw [Evidence.mem_options, Finset.mem_range, Nat.lt_succ_iff]
    exact and_congr_right fun _ ↦ (permits_iff F t R init i d).symm
  rw [Finset.sort_range] at sorted
  have pos := Finset.card_pos.mpr (E.some_option i R)
  dsimp only [best]
  rw [sorted, List.getD_eq_getElem _ _ (by simpa using Nat.sub_lt pos Nat.zero_lt_one),
    Finset.sorted_last_eq_max']
  rfl

section Time

variable {M Q h i d : A → Nat} {w : A → MaskCode} {log msgs rows : A → Word}

@[fun_prop] theorem permits_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc maskEncoding) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime msgs enc encBits) (hr : ComputableInPolyTime rows enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hd : ComputableInPolyTime d enc encUnary) :
    ComputableInPolyTime (fun a ↦ permits (M a) (Q a) (h a) (w a)
      (log a) (msgs a) (rows a) (i a) (d a)) enc encBool := by
  have active := bool_or' (hd.decide_eq' (.const 0)) (readBit_time.comp (hw.snd'.prod hi))
  have trial := writeTab_time (unary_add' hq (.const 1)) hr hi (unaryWord_time hd)
  exact bool_and' active (Records.supports_time hm hq hh hl ha (hw.prod trial) hi)

@[fun_prop] theorem best_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hw : ComputableInPolyTime w enc maskEncoding) (hl : ComputableInPolyTime log enc encBits)
    (ha : ComputableInPolyTime msgs enc encBits) (hr : ComputableInPolyTime rows enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ best (M a) (Q a) (h a) (w a)
      (log a) (msgs a) (rows a) (i a)) enc encUnary := by
  have root := ComputableInPolyTime.fst enc encUnary
  have d := ComputableInPolyTime.snd enc encUnary
  have test := permits_time (hm.comp root) (hq.comp root) (hh.comp root) (hw.comp root)
    (hl.comp root) (ha.comp root) (hr.comp root) (hi.comp root) d
  have options := filterWith test id' (unary_range' (unary_add' hh (.const 1)))
  exact listGetDWithInput options (unary_sub' (length_list' options) (.const 1)) 0

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving
