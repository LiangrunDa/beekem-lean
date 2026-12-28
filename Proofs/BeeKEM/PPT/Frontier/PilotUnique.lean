module

public import Proofs.BeeKEM.PPT.Frontier.PilotBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

def uniqueNames (src : Word) : Bool :=
  let names := left (left (left (left src)))
  allBelow (len names) fun i ↦ allBelow (len names) fun j ↦
    Inspect.implies (decide (left (get names i) = left (get names j))) (decide (i = j))

theorem uniqueNames_time : ComputableInPolyTime uniqueNames encBits encBool := by
  have names := left_time (left_time (left_time (left_time (id' (encIn := encBits)))))
  have first := ComputableInPolyTime.fst encBits encUnary
  have outer := ComputableInPolyTime.fst (encProd encBits encUnary) encUnary
  have j := ComputableInPolyTime.snd (encProd encBits encUnary) encUnary
  have table := names.comp outer.fst'
  have x := left_time (get_time table outer.snd')
  have y := left_time (get_time table j)
  exact allBelow_time (len_time names) (allBelow_time (len_time (names.comp first))
    (Inspect.implies_time (x.decide_eq' y) (outer.snd'.decide_eq' j)))

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

theorem uniqueNames_iff (p : Inputs S W m q r) (z : Nat)
    (w : Plain.Tapes P bits m q (Varying.height q) z) :
    uniqueNames (p.reserve.code z w) = true ↔ Function.Injective (Wide.table w.1.1.1) := by
  simp only [uniqueNames,reserve_value,left_pair,namesCode,len_arr,allBelow_iff,get_arr,
    pairCode,Inspect.implies_iff,decide_eq_true_eq,(W.pk z).injective.eq_iff,Fin.val_inj]
  let e := Wide.code (m z) (q z) (Varying.height q z)
  change (∀ a b, Wide.table w.1.1.1 (e.symm a) = Wide.table w.1.1.1 (e.symm b) → a = b) ↔ _
  constructor
  · intro check a b eq
    apply e.injective
    apply check
    rwa [e.symm_apply_apply,e.symm_apply_apply]
  exact fun inj _ _ eq ↦ e.symm.injective (inj eq)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
