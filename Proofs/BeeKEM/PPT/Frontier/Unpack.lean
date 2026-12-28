module

public import Proofs.BeeKEM.PPT.Frontier.Restore

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
variable {H N : Nat} {X : Type} {Q : Nat → Nat}

def pairData (S : Setup P bits) : MakePair := fun z i x ↦
  (message S z (S.fill z), right (up (left (left x)) i))

theorem pairData_time (p : Inputs S W m q r) : Chooses (pairData S) := by
  have a := ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
  have x := ComputableInPolyTime.snd (encProd encUnary encUnary) encBits
  exact ((pad_time p.size p.good).comp a.fst').prod
    (right_time (up_time (left_time (left_time x)) a.snd'))

theorem pairData_value (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Batch.Pool.Private (P z) X (bits z) H N) (u v : Word) (i : Fin H)
    (ps : Fin N → (P z).PK) (fill : (P z).SK) (ok : fill = S.fill z) :
    pairData S z i.val (pair (pair (store p z write s) u) v) =
      (message S z fill,
        message S z (Batch.Path.parent s.1.1.1.2 (Batch.Pool.place fill ps s.2) i).2) := by
  simp only [pairData, left_pair, ← ok, up_store p z write s i ps fill, pairCode, right_pair]

def rawData (p : Inputs S W m q r) (b : Boxes p) : Expand := fun z i ct x ↦
  let base := left (left x)
  let peers := right (right x)
  let vs := restore p.program b.encrypt z i base peers (left (right x)) ct (message S z (S.fill z))
  let us := rawAnswers (i+1) (right base) (right (left x))
  pair peers (pair (context base) (pair vs us))

def keyData (p : Inputs S W m q r) (b : Boxes p) : Expand := fun z i e x ↦
  let ct := encryptMany b.encrypt z (right (up (left (left x)) i)) (right e) (left e)
  rawData p b z i ct x

def taggedData (p : Inputs S W m q r) (b : Boxes p) : Expand := fun z i ct x ↦
  let base := left (left x)
  let peers := right (right x)
  let vs := restore p.program b.encrypt z i base peers (left (right x)) ct (message S z (S.fill z))
  let aux := left (origin base)
  let u := right (left x)
  let keys := flexAnswers p.program z i (right base) u aux (get u i)
  pair peers (pair (context base) (pair aux (pair vs keys)))

private theorem rawTime (p : Inputs S W m q r) (b : Boxes p)
    {z i : A → Nat} {ct x : A → Word}
    (hz : ComputableInPolyTime z enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime ct enc encBits) (hx : ComputableInPolyTime x enc encBits) :
    ComputableInPolyTime (fun a ↦ rawData p b (z a) (i a) (ct a) (x a)) enc encBits := by
  have base := left_time (left_time hx)
  have peers := right_time (right_time hx)
  have vs := restore_time p.good.time b.time hz hi base peers (left_time (right_time hx))
    hc ((pad_time p.size p.good).comp hz)
  have us := rawAnswers_time (unary_add' hi (.const 1)) (right_time base) (right_time (left_time hx))
  exact pair_time peers (pair_time (right_time (left_time base)) (pair_time vs us))

theorem rawData_time (p : Inputs S W m q r) (b : Boxes p) : Expands (rawData p b) := by
  let code := encProd (encProd encUnary encUnary) encBits
  have a := ComputableInPolyTime.fst code encBits
  exact rawTime p b a.fst'.fst' a.fst'.snd' a.snd' (ComputableInPolyTime.snd code encBits)

theorem keyData_time (p : Inputs S W m q r) (b : Boxes p) : Expands (keyData p b) := by
  let code := encProd (encProd encUnary encUnary) encBits
  have a := ComputableInPolyTime.fst code encBits
  have x := ComputableInPolyTime.snd code encBits
  have ct := encryptMany_time b.time a.fst'.fst'
    (right_time (up_time (left_time (left_time x)) a.fst'.snd')) (right_time a.snd') (left_time a.snd')
  exact rawTime p b a.fst'.fst' a.fst'.snd' ct x

theorem taggedData_time (p : Inputs S W m q r) (b : Boxes p) : Expands (taggedData p b) := by
  let code := encProd (encProd encUnary encUnary) encBits
  have a := ComputableInPolyTime.fst code encBits
  have x := ComputableInPolyTime.snd code encBits
  have base := left_time (left_time x)
  have peers := right_time (right_time x)
  have vs := restore_time p.good.time b.time a.fst'.fst' a.fst'.snd' base peers
    (left_time (right_time x)) a.snd' ((pad_time p.size p.good).comp a.fst'.fst')
  have aux := left_time (left_time (left_time (left_time base)))
  have u := right_time (left_time x)
  have ks := flexAnswers_time p.good.time a.fst'.fst' a.fst'.snd' (right_time base) u aux
    (get_time u a.fst'.snd')
  exact pair_time peers (pair_time (right_time (left_time base)) (pair_time aux (pair_time vs ks)))

def rawAbove (z : Nat) (D : Raw.Delivery (P z) X (bits z) H N) (i : Fin H)
    (s : Raw.Private (P z) X (bits z) H N) (y : Batch.Public (P z) N) : Batch.Pair (P z) :=
  Batch.Path.parent s.1.1.1.1.2 (Batch.Pool.place D.fill y.peer s.1.2) i

def rawPath (z : Nat) (D : Raw.Delivery (P z) X (bits z) H N) (i : Fin H)
    (s : Raw.Private (P z) X (bits z) H N) (y : Batch.Public (P z) N)
    (ct : Fin N → (P z).CT) : Fin H → Version (P z) :=
  let blocks := Batch.Pool.place D.fill y.peer s.1.2
  Function.update (Batch.Path.frames D.fill s.1.1.1.1.2
    (Function.update blocks i (Batch.Path.disclose (P := P z) (blocks i) y.focus)) i.val)
    i (y.pack (rawAbove (bits := bits) z D i s y).1 ct)

theorem rawData_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) (write : X → Word)
    (D : Raw.Delivery (P z) X (bits z) H N) (shape : D.fill = S.fill z ∧ D.encode = S.e z)
    (i : Fin H) (s : Raw.Private (P z) X (bits z) H N) (y : Batch.Public (P z) N)
    (ct : Fin N → (P z).CT) :
    rawData p b z i.val (cipherCode W z ct) (pair (seeds p z write s) (publicInput W z y)) =
      rawViewCode W z y.peer (write s.1.1.2) (rawPath (bits := bits) z D i s y ct)
        (D.values (i.val+1) s) := by
  have inp : publicInput W z y = pair (W.pk z y.focus) (publicCode W z y.peer) := rfl
  simp only [rawData, inp, seeds, left_pair, right_pair, context_store, rows_store,
    rawAnswers_value p z (i.val+1) D shape.2 s, ← shape.1,
    restore_value p b z write s.1 y ct D.fill i]
  rfl

theorem keyData_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) (write : X → Word)
    (D : Raw.Delivery (P z) X (bits z) H N) (shape : D.fill = S.fill z ∧ D.encode = S.e z)
    (i : Fin H) (s : Raw.Private (P z) X (bits z) H N) (y : Batch.Public (P z) N)
    (coins : Fin N → (P z).Coins) (keys : Fin N → (P z).DK) :
    let ct := Batch.encrypt (P := P z) keys (rawAbove (bits := bits) z D i s y).2 coins
    keyData p b z i.val (extras p z coins keys) (pair (seeds p z write s) (publicInput W z y)) =
      rawViewCode W z y.peer (write s.1.1.2) (rawPath (bits := bits) z D i s y ct)
        (D.values (i.val+1) s) := by
  have ext : extras p z coins keys = pair (arr fun j ↦ p.coin.code z (coins j))
      (arr fun j ↦ List.ofFn (S.enc z (keys j))) := rfl
  have msg : right (up (left (seeds p z write s)) i.val) =
      message S z (rawAbove (bits := bits) z D i s y).2 := by
    rw [seeds, left_pair, up_store p z write s.1 i y.peer D.fill, pairCode, right_pair]
    rfl
  simp only [keyData, ext, left_pair, right_pair, msg, encryptMany_value p b z _ keys coins]
  exact rawData_value p b z write D shape i s y _

theorem taggedData_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) (write : X → Word)
    (D : Flex.Delivery (P z) X (bits z) H N) (shape : D.fill = S.fill z)
    (i : Fin H) (s : Flex.Private (P z) X (bits z) H N) (y : Batch.Public (P z) N)
    (ct : Fin N → (P z).CT) :
    taggedData p b z i.val (cipherCode W z ct) (pair (tags p z write s) (publicInput W z y)) =
      flexViewCode S W z y.peer (write s.1.1.2) s.1.1.1.1.1
        (D.rebuild i s y (y.pack (D.above i s y).1 ct)) (Flex.replies i s s.1.1.1.1.1 (s.2 i)) := by
  have inp : publicInput W z y = pair (W.pk z y.focus) (publicCode W z y.peer) := rfl
  simp only [taggedData, inp, tags, left_pair, right_pair, context_store, rows_store,
    origin_store, get_arr, flexAnswers_value p z i s _ _, ← shape,
    restore_value p b z write s.1 y ct D.fill i]
  rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
