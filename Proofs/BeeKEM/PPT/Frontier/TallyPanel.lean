module

public import Proofs.BeeKEM.PPT.Frontier.TallyBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Copies

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def insertTag (j : Nat) (v : Word) : Word :=
  let w := left (right v)
  let draw := left (left (left w))
  let tag := left (left (get (right draw) j))
  pair (left v) (pair w (pair tag (right (right v))))

@[fun_prop] theorem insertTag_time {A : Type} {enc : A ↪ Word}
    {j : A → Nat} {v : A → Word} (hj : ComputableInPolyTime j enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun a ↦ insertTag (j a) (v a)) enc encBits := by
  have w := left_time (right_time hv)
  have draw := left_time (left_time (left_time w))
  have tag := left_time (left_time (get_time (right_time draw) hj))
  exact pair_time (left_time hv) (pair_time w (pair_time tag (right_time (right_time hv))))

theorem insertTag_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat)
    (j : Wide.Slot (q z)) (s : Plain.Tapes P bits m q (Varying.height q) z) :
    insertTag j.val (panel p b z j.val (p.reserve.code z s)) =
      flexViewCode S W z (Training.pool s.1.1.1) (p.reserve.code z s) (Derived.tags s.1.1.1 j)
        (frames s.1.1.1 j) ((S.key z).symm ∘ s.2 j) := by
  rw [panel_value,insertTag,rawViewCode,flexViewCode]
  simp only [left_pair,right_pair,reserve_value,tapesCode,get_arr,Function.comp_apply,
    Setup.enc,Equiv.apply_symm_apply]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally
