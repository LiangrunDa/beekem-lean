module

public import Proofs.BeeKEM.PPT.Frontier.Fields

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {A : Type} {enc : A ↪ Word}
    {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {c : Local} {box : Seal}

def packVersion (parent focus peers cts : Word) : Word :=
  pair parent (pair focus (tab (len peers) fun j ↦ pair (get peers j) (get cts j)))

theorem packVersion_value (W : Wire P) (z : Nat) {N : Nat} (pk : (P z).PK)
    (y : Batch.Public (P z) N) (cs : Fin N → (P z).CT) :
    packVersion (W.pk z pk) (W.pk z y.focus) (publicCode W z y.peer) (cipherCode W z cs) =
      versionCode W z (y.pack pk cs) := by
  simp only [packVersion, publicCode, cipherCode, len_arr, versionCode, Batch.Public.pack,
    List.map_ofFn]
  apply congrArg (pair _)
  apply congrArg (pair _)
  apply tab_eq
  intro j
  simp only [get_arr, Function.comp_apply]

@[fun_prop] theorem packVersion_time {parent focus peers cts : A → Word}
    (hp : ComputableInPolyTime parent enc encBits)
    (hf : ComputableInPolyTime focus enc encBits)
    (hpeers : ComputableInPolyTime peers enc encBits)
    (hcts : ComputableInPolyTime cts enc encBits) :
    ComputableInPolyTime (fun a ↦ packVersion (parent a) (focus a) (peers a) (cts a))
      enc encBits := by
  unfold packVersion
  refine pair_time hp (pair_time hf (tab_time (len_time hpeers) ?_))
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact pair_time (get_time (hpeers.comp a) j) (get_time (hcts.comp a) j)

def encryptMany (box : Seal) (z : Nat) (msg keys coins : Word) : Word :=
  tab (len keys) fun j ↦ box (((z,msg),get keys j),get coins j)

theorem encryptMany_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {N : Nat}
    (x : (P z).SK) (u : Fin N → (P z).DK) (v : Fin N → (P z).Coins) :
    encryptMany b.encrypt z (message S z x) (arr fun j ↦ List.ofFn (S.enc z (u j)))
      (arr fun j ↦ p.coin.code z (v j)) =
      cipherCode W z (Batch.encrypt (P := P z) u x v) := by
  rw [encryptMany, len_arr, cipherCode]
  apply tab_eq
  intro j
  rw [get_arr, get_arr]
  exact b.ok z x (u j) (v j)

@[fun_prop] theorem encryptMany_time {z : A → Nat} {msg keys coins : A → Word}
    (time : SealTime box) (hz : ComputableInPolyTime z enc encUnary)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hkeys : ComputableInPolyTime keys enc encBits)
    (hcoins : ComputableInPolyTime coins enc encBits) :
    ComputableInPolyTime (fun a ↦ encryptMany box (z a) (msg a) (keys a) (coins a))
      enc encBits := by
  unfold encryptMany
  refine tab_time (len_time hkeys) ?_
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have key := get_time (hkeys.comp a) j
  have coin := get_time (hcoins.comp a) j
  unfold SealTime at time
  exact time.comp ((((hz.prod hmsg).comp a).prod key).prod coin)

def layerKeys (c : Local) (z : Nat) (peers row : Word) (real : Bool) : Word :=
  if real then
    tab (len peers) fun j ↦ c.share (z,get peers j,right (left row))
  else left (right row)

private theorem layerKeys_value (p : Inputs S W m q r) (z : Nat) {N : Nat}
    (ps : Fin N → (P z).PK) (l : Batch.Pool.Local (P z) N) (fill : (P z).SK) (real : Bool) :
    layerKeys p.program z (publicCode W z ps) (rowCode p z l) real =
      arr (fun j ↦ List.ofFn (S.enc z (Batch.derived
        (((),(l.1,fun j ↦ (ps j,fill)),l.2) : Batch.Tape (P z) Unit N) real j))) := by
  cases real
  · simp only [layerKeys, Bool.false_eq_true, ite_false, rowCode, right_pair, extraCode, left_pair,
      Batch.derived]
  · simp only [layerKeys, ite_true, publicCode, len_arr, rowCode, left_pair, pairCode, right_pair]
    apply tab_eq
    intro j
    rw [get_arr]
    exact p.good.share z (ps j) l.1.2

private theorem layerKeys_time {z : A → Nat} {peers row : A → Word} {real : A → Bool}
    (time : LocalTime c) (hz : ComputableInPolyTime z enc encUnary)
    (hpeers : ComputableInPolyTime peers enc encBits)
    (hrow : ComputableInPolyTime row enc encBits) (hreal : ComputableInPolyTime real enc encBool) :
    ComputableInPolyTime (fun a ↦ layerKeys c (z a) (peers a) (row a) (real a)) enc encBits := by
  unfold layerKeys
  refine hreal.ite (tab_time (len_time hpeers) ?_) (left_time (right_time hrow))
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have peer := get_time (hpeers.comp a) j
  have secret := (right_time (left_time hrow)).comp a
  exact time.share.comp ((hz.comp a).prod (peer.prod secret))

def makeLayer (c : Local) (box : Seal) (z : Nat) (peers row pk msg : Word) (real : Bool) : Word :=
  let keys := layerKeys c z peers row real
  let cts := encryptMany box z msg keys (right (right row))
  packVersion pk (left (left row)) peers cts

theorem makeLayer_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {N : Nat}
    (ps : Fin N → (P z).PK) (l : Batch.Pool.Local (P z) N)
    (parent : (P z).PK) (x fill : (P z).SK) (real : Bool) :
    makeLayer p.program b.encrypt z (publicCode W z ps) (rowCode p z l)
      (W.pk z parent) (message S z x) real =
      versionCode W z (Batch.Path.frame
        (((l.1,fun j ↦ (ps j,fill)),l.2) : Batch.Path.Block (P z) N) parent x real) := by
  let t : Batch.Tape (P z) Unit N := ((),(l.1,fun j ↦ (ps j,fill)),l.2)
  dsimp only [makeLayer]
  rw [layerKeys_value p z ps l fill real]
  simp only [rowCode, pairCode, extraCode, left_pair, right_pair]
  rw [encryptMany_value p b z x (Batch.derived t real) l.2.2]
  exact packVersion_value W z parent (Batch.view t)
    (Batch.encrypt (P := P z) (Batch.derived t real) x l.2.2)

@[fun_prop] theorem makeLayer_time {z : A → Nat} {peers row pk msg : A → Word} {real : A → Bool}
    (time : LocalTime c) (fast : SealTime box)
    (hz : ComputableInPolyTime z enc encUnary)
    (hpeers : ComputableInPolyTime peers enc encBits)
    (hrow : ComputableInPolyTime row enc encBits)
    (hpk : ComputableInPolyTime pk enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hreal : ComputableInPolyTime real enc encBool) :
    ComputableInPolyTime
      (fun a ↦ makeLayer c box (z a) (peers a) (row a) (pk a) (msg a) (real a)) enc encBits := by
  have keys := layerKeys_time time hz hpeers hrow hreal
  have cts := encryptMany_time fast hz hmsg keys (right_time (right_time hrow))
  exact packVersion_time hpk (left_time (left_time hrow)) hpeers cts

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
