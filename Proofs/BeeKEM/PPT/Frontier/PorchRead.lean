module

public import Proofs.BeeKEM.PPT.Frontier.IntakeFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Intake
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r Q : Nat → Nat} {S : Setup P bits} {W : Wire P}

local notation "H" => Varying.height q

def sideKeys (M : Nat) (v : Word) : Word :=
  let side := right (left (left v))
  let names := left (left (left (left side)))
  tab (M+1) fun i ↦ right (get names i)

def keysKey (m : Nat → Nat) : Nat × Word → Word :=
  fun x ↦ sideKeys (m x.1) (left (right (right x.2)))

def keysEnc (m : Nat → Nat) : Nat × Word → Word :=
  fun x ↦ sideKeys (m x.1) (left (left (right (right x.2))))

private theorem sideKeys_time {A : Type} {enc : A ↪ Word} {M : A → Nat} {v : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun x ↦ sideKeys (M x) (v x)) enc encBits := by
  have side := right_time (left_time (left_time hv))
  have names := left_time (left_time (left_time (left_time side)))
  have x := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact tab_time (unary_add' hm (.const 1)) (right_time (get_time (names.comp x) i))

theorem keysKey_time (p : Inputs S W m q r) :
    ComputableInPolyTime (keysKey m) (encProd encUnary encBits) encBits :=
  sideKeys_time (p.size.members.comp (ComputableInPolyTime.fst encUnary encBits))
    (left_time (right_time (right_time (ComputableInPolyTime.snd encUnary encBits))))

theorem keysEnc_time (p : Inputs S W m q r) :
    ComputableInPolyTime (keysEnc m) (encProd encUnary encBits) encBits :=
  sideKeys_time (p.size.members.comp (ComputableInPolyTime.fst encUnary encBits))
    (left_time (left_time (right_time (right_time (ComputableInPolyTime.snd encUnary encBits)))))

private theorem sideKeys_value (p : Inputs S W m q r) (z : Nat)
    (s : Levels.Groups.FlexTape (P z) (bits z) (m z) (q z) (H z)) :
    sideKeys (m z) (p.tagged.code z s) =
      arr (fun i : User (m z) ↦ message S z ((scene s).1 (Wide.init i)).2) := by
  let head := (p.publicKeys.both p.pairs).both (Source.bits p.size.secret)
  let rows := (p.pairs.both p.extra).vector p.size.height
  let keys := p.keys.vector p.size.height
  change sideKeys (m z) (pair (pair (pair (head.code z s.1.1.1) (p.reserve.code z s.1.1.2))
    (rows.code z s.1.2)) (keys.code z s.2)) = _
  simp only [sideKeys,reserve_value,left_pair,right_pair,Intake.scene]
  apply tab_eq
  intro i
  rw [← init_id (H z) (q z) i,namesCode,get_arr,Equiv.symm_apply_apply,pairCode,right_pair]

theorem keysKey_value (p : Inputs S W m q r) (a : ComputableInPolyTime Q encUnary encNat)
    (z : Nat) (t : KeyTape (P z) (bits z) (m z) (q z) (H z)) :
    keysKey m (z,(keySource p a).code z t) =
      arr (fun i : User (m z) ↦ message S z ((scene t.2.2.1).1 (Wide.init i)).2) := by
  let w := t.2.2
  let peers := arr fun i ↦ pairCode S W z (w.2.1.2 i)
  let tape := pair (p.tagged.code z w.1)
    (pair (pair (pairCode S W z w.2.1.1) peers) (extraCode p z w.2.2))
  change keysKey m (z,pair (pair (encNat t.1.1) (encNat t.1.2)) (pair (encNat t.2.1) tape)) = _
  simp only [keysKey,tape,right_pair,left_pair]
  exact sideKeys_value p z w.1

theorem keysEnc_value (p : Inputs S W m q r) (a : ComputableInPolyTime Q encUnary encNat)
    (z : Nat) (t : EncTape (P z) (bits z) (m z) (q z) (H z)) :
    keysEnc m (z,(encSource p a).code z t) =
      arr (fun i : User (m z) ↦ message S z ((scene t.2.2.1.1).1 (Wide.init i)).2) := by
  let w := t.2.2
  let peers := arr fun i ↦ pairCode S W z (w.1.2.2 i)
  let tape := pair (pair (p.tagged.code z w.1.1) (pair (W.pk z w.1.2.1) peers))
    (extraCode p z w.2)
  change keysEnc m (z,pair (pair (encNat t.1.1) (encNat t.1.2)) (pair (encNat t.2.1) tape)) = _
  simp only [keysEnc,tape,right_pair,left_pair]
  exact sideKeys_value p z w.1.1

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Porch
