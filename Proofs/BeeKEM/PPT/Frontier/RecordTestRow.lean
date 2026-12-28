module

public import Proofs.BeeKEM.PPT.Frontier.RecordTestRows

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def usable (M Q h : Nat) (R : ProfileCode) (i : Nat) (p : Word) : Bool :=
  decide (p.length < focusId M Q h i 0) && layerMark M Q h R p.length

def supports (M Q h : Nat) (log msgs : Word) (R : ProfileCode) (i : Nat) : Bool :=
  ((readRows log msgs i).take (layerKeep R i - 1)).all fun ps ↦ ps.all (usable M Q h R i)

theorem usable_value (R : Levels.Profile M Q) (i : Wide.Slot Q) (p : Tags M Q h) :
    usable M Q h (profileCode R) i.val ((wire M Q h).pk 0 p) =
      Evidence.available R i (Evidence.group symbol p) := by
  obtain ⟨a,rfl⟩ := symbol_bijective.2 p
  rw [symbol_value a, Bool.eq_iff_iff, Evidence.available_iff]
  simp only [usable, unaryWord_length, Bool.and_eq_true, decide_eq_true_eq,
    prior_iff, layerMark_value, Evidence.mem_group, symbol_bijective.1.eq_iff, exists_eq_left]

theorem supports_value (k : Nat) (t : Transcript (User M)) (R : Levels.Profile M Q)
    (i : Wide.Slot Q) :
    supports M Q h (logCode t.log) (messages M Q h t.dag t.log (Q+1)) (profileCode R) i.val =
      (((Evidence.byLog Q h k t).inputs i).take (R.keep i - 1)).all
        (fun ps ↦ ps.all (Evidence.available R i)) := by
  simp only [supports, readRows_value, layerKeep_value, inputs_observed, ← List.map_take,
    List.all_map, Function.comp_def]
  congr 1
  funext ps
  congr 1
  funext p
  exact usable_value R i p

theorem supports_iff (k : Nat) (t : Transcript (User M)) (R : Levels.Profile M Q)
    (i : Wide.Slot Q) :
    supports M Q h (logCode t.log) (messages M Q h t.dag t.log (Q+1)) (profileCode R) i.val =
      true ↔
      ∀ l ps, ((Evidence.byLog Q h k t).inputs i)[l]? = some ps → l+1 < R.keep i →
        ∀ s ∈ ps, ∃ a ∈ s, Wide.old i a ∧ R.mark a = true := by
  rw [supports_value k]
  simp only [List.all_eq_true, Evidence.available_iff]
  constructor
  · intro ok l ps hit lt
    apply ok ps
    exact List.mem_iff_getElem?.mpr ⟨l, by
      rw [List.getElem?_take, ite_eq_left (show l < R.keep i - 1 by omega), hit]⟩
  intro ok ps mem
  obtain ⟨l, hit⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at hit
  split at hit
  · exact ok l ps hit (by omega)
  · contradiction

section Time
variable {M Q h i : A → Nat} {log msgs p : A → Word} {R : A → ProfileCode}

@[fun_prop] theorem usable_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hr : ComputableInPolyTime R enc profileEncoding) (hi : ComputableInPolyTime i enc encUnary)
    (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun x ↦ usable (M x) (Q x) (h x) (R x) (i x) (p x)) enc encBool := by
  have idx := length_bits.comp hp
  exact bool_and' (unary_lt' idx (focusId_time hm hq hh hi (.const 0)))
    (layerMark_time hm hq hh hr idx)

@[fun_prop] theorem supports_time (hm : ComputableInPolyTime M enc encUnary)
    (hq : ComputableInPolyTime Q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hl : ComputableInPolyTime log enc encBits) (hmsg : ComputableInPolyTime msgs enc encBits)
    (hr : ComputableInPolyTime R enc profileEncoding) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x ↦ supports (M x) (Q x) (h x) (log x) (msgs x) (R x) (i x))
      enc encBool := by
  have rows := readRows_time hl hmsg hi
  have low := listTakeWithInput rows (unary_sub' (layerKeep_time hr hi) (.const 1))
  have base := ComputableInPolyTime.fst enc encBits
  have p := ComputableInPolyTime.snd enc encBits
  have read := usable_time (hm.comp base) (hq.comp base) (hh.comp base) (hr.comp base)
    (hi.comp base) p
  have par := ComputableInPolyTime.fst enc (encList encBits)
  have ps := ComputableInPolyTime.snd enc (encList encBits)
  exact allWith (allWith read par ps) id' low

end Time

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
