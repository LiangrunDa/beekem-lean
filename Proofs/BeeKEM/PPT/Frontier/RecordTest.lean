module

public import Proofs.BeeKEM.PPT.Frontier.RecordTestRow

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

def accepts (M Q h k : Nat) (log msgs : Word) (R : ProfileCode) : Bool :=
  Inspect.walletOK Q k log R.1 && allBelow (Q+1) (supports M Q h log msgs R)

theorem accepts_iff (M Q h k : Nat) (t : Transcript (User M)) (R : Levels.Profile M Q) :
    accepts M Q h k (logCode t.log) (messages M Q h t.dag t.log (Q+1)) (profileCode R) = true ↔
      (Levels.Evidence.byLog Q h k t).Valid R := by
  have leaves : (profileCode R).1 = maskBits R.leaves := rfl
  rw [accepts, Bool.and_eq_true, leaves, Inspect.walletOK_iff, allBelow_iff]
  constructor
  · rintro ⟨free, rows⟩
    obtain ⟨ini, depth⟩ :=
      (Evidence.wallet (z := symbol (M := M) (Q := Q) (h := h)) (t := t)).mp free
    exact ⟨ini, fun i ↦ ⟨depth i, (supports_iff k t R i).mp (rows i)⟩⟩
  · intro good
    exact ⟨Evidence.Valid.wallet_of_view (z := symbol (M := M) (Q := Q) (h := h)) (t := t) good,
      fun i ↦ (supports_iff k t R i).mpr (good.2 i).2⟩

@[fun_prop] theorem accepts_time {M Q h k : A → Nat} {log msgs : A → Word} {R : A → ProfileCode}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime log enc encBits) (hmsg : ComputableInPolyTime msgs enc encBits)
    (hr : ComputableInPolyTime R enc profileEncoding) :
    ComputableInPolyTime (fun x ↦ accepts (M x) (Q x) (h x) (k x) (log x) (msgs x) (R x))
      enc encBool := by
  have wallet := Inspect.walletOK_time hq hk hl hr.fst'
  have base := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have row := supports_time (hm.comp base) (hq.comp base) (hh.comp base)
    (hl.comp base) (hmsg.comp base) (hr.comp base) i
  unfold accepts
  exact bool_and' wallet (allBelow_time (unary_add' hq (.const 1)) row)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
