module

public import Proofs.BeeKEMVariants.D1.Simulation.Boolean
public import Proofs.BeeKEM.PPT.Frontier.Layout
public import Proofs.BeeKEM.PPT.Frontier.Fields
public import Proofs.BeeKEM.PPT.Frontier.TreeMessageCache

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Exec
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer PPT PPT.Frontier
open PPT.Frontier.Fields (left right pair left_pair right_pair left_time right_time pair_time)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic.Embedding
open Boolean (BitLayout)
open Replay (Rule)
open Controller (Role)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {C : Local} {z B : ℕ}

def off : Word := pair [] []
def on (w : Word) : Word := pair [true] w

def optional {X : Type} (f : X → Word) : Option X → Word
  | none => off
  | some x => on (f x)

def boxCode (W : Wire P) (z : ℕ) {n : ℕ} (v : (P z).PK × Bits n) :=
  pair (W.pk z v.1) (List.ofFn v.2)

def sideCode (S : Setup P bits) (W : Wire P) (z : ℕ) (v : MaterialAt P bits z)
    (r : Bool) : Word :=
  pair (pair (W.pk z (v.temp r).1) (PPT.message S z (v.temp r).2))
    (pair (List.ofFn (v.mask r)) (optional (boxCode W z) (v.overrideBox r)))

def encode (S : Setup P bits) (W : Wire P) (z : ℕ) (v : MaterialAt P bits z) : Word :=
  pair (pair (pair (W.pk z v.pair.1) (PPT.message S z v.pair.2)) (List.ofFn v.word))
    (pair (sideCode S W z v false) (sideCode S W z v true))

def makeSide (C : Local) (z l : ℕ) (v : Word) : Word :=
  pair (frame (C.pair (z,v.take l))) (pair (v.drop l) off)

def build (C : Local) (z l n : ℕ) (v : Word) : Word :=
  let body := v.drop l
  let tail := body.drop n
  pair (pair (frame (C.pair (z,v.take l))) (body.take n))
    (pair (makeSide C z l (tail.take (l+n))) (makeSide C z l (tail.drop (l+n))))

section Time
variable {X : Type} {e : X ↪ Word} {Z l n : X → ℕ} {u : X → Word}

theorem makeSide_time (tc : LocalTime C) (hz : ComputableInPolyTime Z e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ makeSide C (Z x) (l x) (u x)) e encBits :=
  pair_time (frame_time.comp (tc.pair.comp (hz.prod (take_time hu hl))))
    (pair_time (bitsDropWithInput hu hl) (.const off))

theorem build_time (tc : LocalTime C) (hz : ComputableInPolyTime Z e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ build C (Z x) (l x) (n x) (u x)) e encBits := by
  have body := bitsDropWithInput hu hl
  have tail := bitsDropWithInput body hn
  have span := unary_add' hl hn
  exact pair_time (pair_time (frame_time.comp (tc.pair.comp (hz.prod (take_time hu hl))))
    (take_time body hn))
    (pair_time (makeSide_time tc hz hl (take_time tail span))
      (makeSide_time tc hz hl (bitsDropWithInput tail span)))

end Time

private theorem cut_words {l n : ℕ} (t : Bits l × Bits n) :
    let w := ((BitLayout.word l).pair (BitLayout.word n)).render t
    w.take l = List.ofFn t.1 ∧ w.drop l = List.ofFn t.2 :=
  ⟨BitLayout.pair_left (BitLayout.word l) (BitLayout.word n) t,
    BitLayout.pair_right (BitLayout.word l) (BitLayout.word n) t⟩

private theorem cut_sides {l n : ℕ} (t : Bool → Bits l × Bits n) :
    let side := (BitLayout.word l).pair (BitLayout.word n)
    let w := side.both.render t
    w.take (l+n) = side.render (t false) ∧ w.drop (l+n) = side.render (t true) := by
  let side := (BitLayout.word l).pair (BitLayout.word n)
  exact ⟨BitLayout.pair_left side side (t false,t true),
    BitLayout.pair_right side side (t false,t true)⟩

theorem build_eq (hc : PairCorrect S W C) (x : Raw S z) :
    build C z (S.pairs z).length (bits z)
      ((BitLayout.bucket (S.pairs z).length (bits z)).render x) =
    encode S W z (generate S z x) := by
  let a := BitLayout.word (S.pairs z).length
  let b := BitLayout.word (bits z)
  let c := (a.pair b).both
  have p := a.pair_left (b.pair c) x
  have q := a.pair_right (b.pair c) x
  have u := b.pair_left c x.2
  have v := b.pair_right c x.2
  obtain ⟨l,r⟩ := cut_sides x.2.2
  obtain ⟨lf,ls⟩ := cut_words (x.2.2 false)
  obtain ⟨rf,rs⟩ := cut_words (x.2.2 true)
  unfold build
  dsimp only
  change ((a.pair (b.pair c)).render x).take (S.pairs z).length = List.ofFn x.1 at p
  change ((a.pair (b.pair c)).render x).drop (S.pairs z).length = _ at q
  change ((b.pair c).render x.2).take (bits z) = List.ofFn x.2.1 at u
  change ((b.pair c).render x.2).drop (bits z) = _ at v
  change (c.render x.2.2).take _ = _ at l
  change (c.render x.2.2).drop _ = _ at r
  rw [show BitLayout.bucket (S.pairs z).length (bits z) = a.pair (b.pair c) from rfl]
  rw [p,q,u,v,l,r,makeSide,makeSide,lf,ls,rf,rs,hc,hc,hc]
  rfl

def isSession (k : Role) := decide (k = .session)
def payloadWord (session : Bool) (v : Word) : Word :=
  if session then right (left v) else right (left (left v))

theorem payload_eq (k : Role) (v : MaterialAt P bits z) :
    payloadWord (isSession k) (encode S W z v) =
      List.ofFn (Controller.message (primitive S z) k v) := by
  cases k <;> simp [isSession,payloadWord,encode,left_pair,right_pair,Controller.message,
    primitive,PPT.message]

def supplyAt (q a : ℕ) (hk v : Word) : Word :=
  if a = q then
    pair (pair (pair (right (left hk)) (right (left (left v)))) (right (left v))) (right v)
  else v

private theorem hk_eq (v : Input (P z)) :
    Wire.keyInput S W frame z v = pair (pair (W.pk z v.focus) (W.pk z v.recipient))
      (List.ofFn (S.key z v.tested)) := rfl

theorem supplyAt_eq (q a : Fin B) (v : Input (P z)) (x : Work P bits z B) :
    supplyAt q.val a.val (Wire.keyInput S W frame z v) (encode S W z (x a)) =
      encode S W z (supply z x q v.recipient a) := by
  by_cases same : a = q
  · subst a
    simp only [supplyAt,supply,Function.update_self,hk_eq,encode,sideCode,↓reduceIte,
      left_pair,right_pair]
  simp [supplyAt,supply,Fin.val_inj,same]

def putSide (e w : Word) := pair (left e) (pair (left (right e)) (on w))

def replaceAt (b a : ℕ) (session r : Bool) (hk v : Word) : Word :=
  if a = b then
    let w := pair (left (left hk)) ((payloadWord session v).zipWith Bool.xor (right hk))
    let l := left (right v)
    let h := right (right v)
    pair (left v) (if r then pair l (putSide h w) else pair (putSide l w) h)
  else v

private theorem override_eq (k : Role) (r : Bool) (v : Input (P z)) (y : MaterialAt P bits z) :
    replaceAt 0 0 (isSession k) r (Wire.keyInput S W frame z v) (encode S W z y) =
      encode S W z (Controller.replaceBox y r
        (v.focus,BeeKEMVariants.xor (Controller.message (primitive S z) k y) (S.key z v.tested))) := by
  rw [replaceAt,payload_eq,hk_eq,right_pair,KeyLaw.xor_word]
  cases r <;>
    simp [Controller.replaceBox,putSide,encode,sideCode,optional,boxCode,left_pair,right_pair] <;>
      rfl

theorem replaceAt_eq {A : Type} (L : Controller.Program B (P z).PK (P z).SK (Bits (bits z)) A)
    (b a : Fin B) (r : Bool) (v : Input (P z)) (y : Draws S z B) :
    replaceAt b.val a.val (isSession (L.role b)) r (Wire.keyInput S W frame z v)
      (encode S W z (draw S z y a)) =
      encode S W z (Boolean.box S z L r v b y a) := by
  by_cases same : a = b
  · subst a
    simpa only [Boolean.box,inject,payload,Function.update_self,replaceAt,↓reduceIte] using
      (override_eq (S := S) (W := W) (L.role b) r v (draw S z y b))
  simp [replaceAt,Boolean.box,inject,Fin.val_inj,same]

section Time
variable {X : Type} {e : X ↪ Word} {a q : X → ℕ} {hk u : X → Word} {s r : X → Bool}

theorem payload_time (hs : ComputableInPolyTime s e encBool)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ payloadWord (s x) (u x)) e encBits :=
  hs.ite (right_time (left_time hu)) (right_time (left_time (left_time hu)))

theorem supplyAt_time (hq : ComputableInPolyTime q e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hh : ComputableInPolyTime hk e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ supplyAt (q x) (a x) (hk x) (u x)) e encBits := by
  have kp := pair_time (right_time (left_time hh)) (right_time (left_time (left_time hu)))
  exact (ha.decide_eq' hq).ite_decide
    (pair_time (pair_time kp (right_time (left_time hu))) (right_time hu)) hu

private theorem on_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ on (u x)) e encBits :=
  pair_time (.const [true]) hu

private theorem putSide_time (hu : ComputableInPolyTime u e encBits)
    (hh : ComputableInPolyTime hk e encBits) :
    ComputableInPolyTime (fun x ↦ putSide (u x) (hk x)) e encBits :=
  pair_time (left_time hu) (pair_time (left_time (right_time hu)) (on_time hh))

theorem replaceAt_time (hq : ComputableInPolyTime q e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (hs : ComputableInPolyTime s e encBool)
    (hr : ComputableInPolyTime r e encBool) (hh : ComputableInPolyTime hk e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ replaceAt (q x) (a x) (s x) (r x) (hk x) (u x)) e encBits := by
  have w := pair_time (left_time (left_time hh))
    (bitsZipWithInput Bool.xor (payload_time hs hu) (right_time hh))
  have l := left_time (right_time hu)
  have h := right_time (right_time hu)
  have sides := hr.ite (pair_time l (putSide_time h w)) (pair_time (putSide_time l w) h)
  exact (ha.decide_eq' hq).ite_decide (pair_time (left_time hu) sides) hu

end Time

def edgePart (r : Bool) (v : Word) :=
  if r then right (right v) else left (right v)

theorem edgePart_eq (r : Bool) (v : MaterialAt P bits z) :
    edgePart r (encode S W z v) = sideCode S W z v r := by
  cases r <;> simp [edgePart,encode,left_pair,right_pair]

def cipher (C : Local) (z : ℕ) (session r : Bool) (pk u : Word) (s : ℕ) : Word :=
  let part := edgePart r u
  let fixed := right (right part)
  let tmp := left part
  if left fixed = [true] then right fixed
  else pair (left tmp)
    (if (if r then 1 else 0) < s then left (right part)
     else (payloadWord session u).zipWith Bool.xor (C.share (z,pk,right tmp)))

private theorem threshold (r : Bool) (s : Rule) :
    ((if r then 1 else 0) < s.val) ↔ Replay.low r < s := by
  cases r <;> rfl

theorem cipher_eq (hc : ShareCorrect S W C) (k : Role) (r : Bool)
    (pk : (P z).PK) (u : MaterialAt P bits z) (s : Rule) :
    cipher C z (isSession k) r (W.pk z pk) (encode S W z u) s.val =
      boxCode W z (Controller.cipher (primitive S z) k r pk u s) := by
  unfold cipher
  rw [edgePart_eq,payload_eq,Controller.cipher]
  cases h : u.overrideBox r with
  | some v => simp [sideCode,h,optional,on,left_pair,right_pair]
  | none =>
    by_cases cut : Replay.low r < s
    · simp [sideCode,h,optional,off,left_pair,right_pair,threshold,cut,boxCode]
    · simp [sideCode,h,optional,off,left_pair,right_pair,threshold,cut,boxCode,hc z,
        KeyLaw.xor_word]
      rfl

section Time
variable {X : Type} {e : X ↪ Word} {Z s : X → ℕ} {pk u : X → Word} {k r : X → Bool}

theorem edgePart_time (hr : ComputableInPolyTime r e encBool)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ edgePart (r x) (u x)) e encBits :=
  hr.ite (right_time (right_time hu)) (left_time (right_time hu))

theorem cipher_time (tc : LocalTime C) (hz : ComputableInPolyTime Z e encUnary)
    (hk : ComputableInPolyTime k e encBool) (hr : ComputableInPolyTime r e encBool)
    (hp : ComputableInPolyTime pk e encBits) (hu : ComputableInPolyTime u e encBits)
    (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun x ↦ cipher C (Z x) (k x) (r x) (pk x) (u x) (s x))
      e encBits := by
  have side := edgePart_time hr hu
  have fixed := right_time (right_time side)
  have tmp := left_time side
  have shared := tc.share.comp (hz.prod (hp.prod (right_time tmp)))
  have mask := unary_lt' (hr.ite (.const 1) (.const 0)) hs
  have actual := bitsZipWithInput Bool.xor (payload_time hk hu) shared
  have body := mask.ite_decide (left_time (right_time side)) actual
  exact ((left_time fixed).decide_eq' (.const [true])).ite_decide
    (right_time fixed) (pair_time (left_time tmp) body)

end Time

def publicKey (u : Word) := left (left (left u))
def privateKey (u : Word) := right (left (left u))

def childKey (W : Wire P) (z : ℕ) (pub : Fin B → (P z).PK) : Replay.Child B → Word
  | .skip => off
  | .leaf i | .fork i => on (W.pk z (pub i))

def packetCode (W : Wire P) (z : ℕ) {n : ℕ} (p : Controller.Packet (P z).PK (Bits n)) :=
  pair (optional (W.pk z) p.recipient)
    (pair (optional (boxCode W z) (p.boxes false)) (optional (boxCode W z) (p.boxes true)))

def emitSide (C : Local) (z : ℕ) (session r : Bool) (child u : Word) (s : ℕ) :=
  if left child = [true] then on (cipher C z session r (right child) u s) else off

def packet (C : Local) (z : ℕ) (session : Bool) (l h u : Word) (s : ℕ) :=
  pair (if session then off else on (publicKey u))
    (pair (emitSide C z session false l u s) (emitSide C z session true h u s))

theorem publicKey_eq (u : MaterialAt P bits z) :
    publicKey (encode S W z u) = W.pk z u.pair.1 := by
  simp [publicKey,encode,left_pair]

theorem privateKey_eq (u : MaterialAt P bits z) :
    privateKey (encode S W z u) = PPT.message S z u.pair.2 := by
  simp [privateKey,encode,left_pair,right_pair]

theorem emitSide_eq (hc : ShareCorrect S W C) (k : Role) (r : Bool)
    (edge : Bool → Replay.Child B) (pub : Fin B → (P z).PK) (u : MaterialAt P bits z) (s : Rule) :
    emitSide C z (isSession k) r (childKey W z pub (edge r)) (encode S W z u) s.val =
      optional (boxCode W z)
        ((Controller.packet (primitive S z) k edge pub u s).boxes r) := by
  cases h : edge r <;>
    simp [Controller.packet,h,emitSide,childKey,on,off,left_pair,right_pair,cipher_eq hc,optional]

theorem packet_eq (hc : ShareCorrect S W C) (k : Role) (edge : Bool → Replay.Child B)
    (pub : Fin B → (P z).PK) (u : MaterialAt P bits z) (s : Rule) :
    packet C z (isSession k) (childKey W z pub (edge false)) (childKey W z pub (edge true))
      (encode S W z u) s.val =
    packetCode W z (Controller.packet (primitive S z) k edge pub u s) := by
  rw [packet,emitSide_eq hc,emitSide_eq hc,publicKey_eq,packetCode]
  cases k <;> rfl

def available (j i : ℕ) (member : Bool) (u : Word) :=
  if decide (i ≤ j) && member then on (privateKey u) else off

theorem available_eq {A : Type} (L : Controller.Program B (P z).PK (P z).SK (Bits (bits z)) A)
    (d : Replay.Env B (MaterialAt P bits z)) (j i : Fin B) :
    available j.val i.val (decide (L.role i = .member)) (encode S W z (d i).1) =
      optional (PPT.message S z) (Controller.available L d j i) := by
  simp only [available,privateKey_eq,Bool.and_eq_true,decide_eq_true_eq,Controller.available,
    Fin.le_def]
  split <;> rfl

section Time
variable {X : Type} {e : X ↪ Word} {Z s i j : X → ℕ}
    {l h u : X → Word} {k r : X → Bool}

theorem publicKey_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ publicKey (u x)) e encBits :=
  left_time (left_time (left_time hu))

theorem emitSide_time (tc : LocalTime C) (hz : ComputableInPolyTime Z e encUnary)
    (hk : ComputableInPolyTime k e encBool) (hr : ComputableInPolyTime r e encBool)
    (hl : ComputableInPolyTime l e encBits) (hu : ComputableInPolyTime u e encBits)
    (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun x ↦ emitSide C (Z x) (k x) (r x) (l x) (u x) (s x))
      e encBits :=
  ((left_time hl).decide_eq' (.const [true])).ite_decide
    (on_time (cipher_time tc hz hk hr (right_time hl) hu hs)) (.const off)

theorem packet_time (tc : LocalTime C) (hz : ComputableInPolyTime Z e encUnary)
    (hk : ComputableInPolyTime k e encBool) (hl : ComputableInPolyTime l e encBits)
    (hh : ComputableInPolyTime h e encBits) (hu : ComputableInPolyTime u e encBits)
    (hs : ComputableInPolyTime s e encUnary) :
    ComputableInPolyTime (fun x ↦ packet C (Z x) (k x) (l x) (h x) (u x) (s x)) e encBits :=
  pair_time (hk.ite (.const off) (on_time (publicKey_time hu)))
    (pair_time (emitSide_time tc hz hk (.const false) hl hu hs)
      (emitSide_time tc hz hk (.const true) hh hu hs))

theorem available_time (hj : ComputableInPolyTime j e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hk : ComputableInPolyTime k e encBool)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ available (j x) (i x) (k x) (u x)) e encBits :=
  (bool_and' (unary_le' hi hj) hk).ite (on_time (right_time (left_time (left_time hu)))) (.const off)

end Time

section Tables

def workCode (S : Setup P bits) (W : Wire P) (z : ℕ) (x : Work P bits z B) :=
  Fields.arr fun i ↦ encode S W z (x i)

def laneCode (S : Setup P bits) (W : Wire P) (z : ℕ) (d : Replay.Env B (MaterialAt P bits z)) :=
  pair (workCode S W z (fun i ↦ (d i).1)) (Fields.arr fun i ↦ encUnary (d i).2.val)

def buildTable (C : Local) (z l n B : ℕ) (v : Word) :=
  Fields.tab B fun i ↦ build C z l n (Product.part (3*(l+n)) i v)

theorem buildTable_eq (hc : PairCorrect S W C) (x : Draws S z B) :
    buildTable C z (S.pairs z).length (bits z) B
      (((BitLayout.bucket (S.pairs z).length (bits z)).rows B).render x) =
      workCode S W z (draw S z x) := by
  unfold buildTable workCode
  apply Fields.tab_eq
  intro i
  rw [← BitLayout.bucket_size,BitLayout.row_part,build_eq hc]
  rfl

def supplyTable (B q : ℕ) (hk x : Word) :=
  Fields.tab B fun i ↦ supplyAt q i hk (Fields.get x i)

theorem supplyTable_eq (q : Fin B) (v : Input (P z)) (x : Work P bits z B) :
    supplyTable B q.val (Wire.keyInput S W frame z v) (workCode S W z x) =
      workCode S W z (supply z x q v.recipient) := by
  unfold supplyTable workCode
  exact Fields.tab_eq fun i ↦ by rw [Fields.get_arr,supplyAt_eq]

def replaceTable (B b : ℕ) (session r : Bool) (hk x : Word) :=
  Fields.tab B fun i ↦ replaceAt b i session r hk (Fields.get x i)

theorem replaceTable_eq {A : Type} (L : Controller.Program B (P z).PK (P z).SK (Bits (bits z)) A)
    (b : Fin B) (r : Bool) (v : Input (P z)) (y : Draws S z B) :
    replaceTable B b.val (isSession (L.role b)) r (Wire.keyInput S W frame z v)
      (workCode S W z (draw S z y)) = workCode S W z (Boolean.box S z L r v b y) := by
  unfold replaceTable workCode
  exact Fields.tab_eq fun i ↦ by rw [Fields.get_arr,replaceAt_eq]

def plain (B : ℕ) (x : Word) := pair x (Fields.tab B fun _ ↦ encUnary 0)

theorem plain_eq (x : Work P bits z B) :
    plain B (workCode S W z x) = laneCode S W z (Replay.plain x) := by
  unfold plain laneCode
  exact congrArg (Fields.pair (workCode S W z x)) (Fields.tab_eq fun _ ↦ rfl)

def start (B b s : ℕ) (d y : Word) :=
  pair (Fields.tab B fun i ↦ if i < b then Fields.get (left d) i else Fields.get y i)
    (Fields.tab B fun i ↦ if i < b then Fields.get (right d) i
      else if i = b then encUnary s else encUnary 0)

theorem start_eq (d : Replay.Env B (MaterialAt P bits z)) (b : Fin B)
    (s : Rule) (y : Work P bits z B) :
    start B b.val s.val (laneCode S W z d) (workCode S W z y) =
      laneCode S W z (Replay.start d b s y) := by
  unfold start laneCode workCode
  refine congrArg₂ Fields.pair (Fields.tab_eq ?_) (Fields.tab_eq ?_)
  · intro i
    simp only [left_pair,Fields.get_arr,Replay.start,Fin.lt_def]
    split <;> rfl
  · intro i
    simp only [right_pair,Fields.get_arr,Replay.start,Fin.lt_def,Fin.val_inj]
    split_ifs <;> rfl

section Time
variable {X : Type} {e : X ↪ Word} {Z l n size b s : X → ℕ}
    {k r : X → Bool} {hk d y : X → Word}

theorem buildTable_time (tc : LocalTime C) (hz : ComputableInPolyTime Z e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hB : ComputableInPolyTime size e encUnary) (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ buildTable C (Z x) (l x) (n x) (size x) (y x)) e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have len := unary_mul' (.const 3) (unary_add' hl hn)
  exact Fields.tab_time hB (build_time tc (hz.comp a) (hl.comp a) (hn.comp a)
    (Product.part_time (len.comp a) i (hy.comp a)))

theorem supplyTable_time (hB : ComputableInPolyTime size e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hh : ComputableInPolyTime hk e encBits)
    (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ supplyTable (size x) (b x) (hk x) (y x)) e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  exact Fields.tab_time hB
    (supplyAt_time (hb.comp a) i (hh.comp a) (Fields.get_time (hy.comp a) i))

theorem replaceTable_time (hB : ComputableInPolyTime size e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hsess : ComputableInPolyTime k e encBool)
    (hr : ComputableInPolyTime r e encBool) (hh : ComputableInPolyTime hk e encBits)
    (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ replaceTable (size x) (b x) (k x) (r x) (hk x) (y x))
      e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  exact Fields.tab_time hB (replaceAt_time (hb.comp a) i (hsess.comp a) (hr.comp a)
    (hh.comp a) (Fields.get_time (hy.comp a) i))

theorem plain_time (hB : ComputableInPolyTime size e encUnary)
    (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ plain (size x) (y x)) e encBits :=
  pair_time hy (Fields.tab_time hB (.const (encUnary 0)))

theorem start_time (hB : ComputableInPolyTime size e encUnary)
    (hb : ComputableInPolyTime b e encUnary) (hs : ComputableInPolyTime s e encUnary)
    (hd : ComputableInPolyTime d e encBits) (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun x ↦ start (size x) (b x) (s x) (d x) (y x)) e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have earlier := unary_lt' i (hb.comp a)
  have data := earlier.ite_decide (Fields.get_time (left_time (hd.comp a)) i)
    (Fields.get_time (hy.comp a) i)
  have unary : ComputableInPolyTime encUnary encUnary encBits := of_eq fun _ ↦ rfl
  have current := (i.decide_eq' (hb.comp a)).ite_decide (unary.comp (hs.comp a))
    (.const (encUnary 0))
  have rules := earlier.ite_decide (Fields.get_time (right_time (hd.comp a)) i) current
  exact pair_time (Fields.tab_time hB data) (Fields.tab_time hB rules)

end Time
end Tables

section Budget

open Fields (arr)
open Fields.TreeStack (size_pair size_unary)

variable {T : ℕ} {rows : Fin T → Work P bits z B}
    {d : Replay.Env B (MaterialAt P bits z)}

def Covered (rows : Fin T → Work P bits z B)
    (d : Replay.Env B (MaterialAt P bits z)) : Prop :=
  ∀ i, ∃ j, (d i).1 = rows j i

theorem covered_plain (rows : Fin T → Work P bits z B) (j : Fin T) :
    Covered rows (Replay.plain (rows j)) :=
  fun _ ↦ ⟨j,rfl⟩

theorem Covered.start (h : Covered rows d) (b : Fin B) (s : Rule) (j : Fin T) :
    Covered rows (Replay.start d b s (rows j)) := by
  intro i
  unfold Replay.start
  split
  · exact h i
  · exact ⟨j,rfl⟩

private theorem words_bound {m : ℕ} (xs : List Word) (h : ∀ x ∈ xs, x.length ≤ m) :
    (encList encBits xs).length ≤ xs.length * (2*m+1) := by
  induction xs with
  | nil => simp only [encList_nil, List.length_nil, Nat.zero_mul, le_refl]
  | cons x xs ih =>
    have first := h x (List.mem_cons_self ..)
    have later := ih (fun a ha ↦ h a (List.mem_cons_of_mem x ha))
    simp only [encList_cons, List.length_append, length_delimit, encBits_apply,
      List.length_cons]
    rw [Nat.succ_mul xs.length (2*m+1)]
    omega

private theorem arr_bound {m : ℕ} (f : Fin B → Word) (h : ∀ i, (f i).length ≤ m) :
    (arr f).length ≤ B * (2*m+1) := by
  have p := words_bound (m := m) (List.ofFn f) (by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact h i)
  rw [List.length_ofFn] at p
  exact p

def bank (S : Setup P bits) (W : Wire P) (z : ℕ) (rows : Fin T → Work P bits z B) :=
  arr (fun j ↦ workCode S W z (rows j))

def memory (B m : ℕ) := 2 * (B * (2*m+1)) + 1 + B * 5

theorem Covered.length (h : Covered rows d) :
    (laneCode S W z d).length ≤ memory B (bank S W z rows).length := by
  rw [laneCode, size_pair]
  have mat : (workCode S W z (fun i ↦ (d i).1)).length ≤
      B * (2 * (bank S W z rows).length + 1) := by
    apply arr_bound
    intro i
    obtain ⟨j,hj⟩ := h i
    simp only [hj]
    exact (Fields.MessageSize.field (fun i ↦ encode S W z (rows j i)) i).trans
      (Fields.MessageSize.field (fun j ↦ workCode S W z (rows j)) j)
  have rul : (arr fun i ↦ encUnary (d i).2.val).length ≤ B * (2 * 2 + 1) := by
    apply arr_bound
    intro i
    rw [size_unary]
    exact Nat.le_of_lt_succ (d i).2.isLt
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 mat) 1) rul

theorem Covered.take (h : Covered rows d) :
    (laneCode S W z d).take (memory B (bank S W z rows).length) = laneCode S W z d :=
  List.take_of_length_le h.length

theorem memory_time {X : Type} {e : X ↪ Word} {size : X → ℕ} {w : X → Word}
    (hB : ComputableInPolyTime size e encUnary) (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ memory (size x) (w x).length) e encUnary := by
  have hl := (encoding_length encBits).comp hw
  have field := unary_add' (unary_mul' (.const 2) hl) (.const 1)
  exact unary_add' (unary_add' (unary_mul' (.const 2) (unary_mul' hB field)) (.const 1))
    (unary_mul' hB (.const 5))

end Budget

end BeeKEMVariants.Dynamic.D1Exec
