module

public import Proofs.BeeKEM.PPT.Words

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open IdealSecret Oracle
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

structure Wire (P : Nat → Suite) where
  pk : ∀ z, (P z).PK ↪ Word
  ct : ∀ z, (P z).CT ↪ Word

structure Local where
  pair : Nat × Word → Word × Word
  share : Nat × Word × Word → Word
  encrypt : ((Nat × Word) × Word) × Word → Word

variable {P : Nat → Suite} {bits : Nat → Nat}
    (S : Setup P bits) (W : Wire P) (C : Local) (join : Word × Word → Word)

def Wire.keyInput : KeyEncoding P := fun z y ↦
  join (join (W.pk z y.focus,W.pk z y.recipient),List.ofFn (S.enc z y.tested))

def Wire.rootInput (W : Wire P) (bits : Nat → Nat) (join : Word × Word → Word) :
    RootEncoding P bits := fun z pk t ↦ join (W.pk z pk,List.ofFn t)

def Wire.ciphertext (W : Wire P) : CTEncoding P := fun z ↦ W.ct z

def PairCorrect : Prop := ∀ z (t : Bits (S.pairs z).length),
  let p := ((S.pairs z).run t).value
  C.pair (z,List.ofFn t) = (W.pk z p.1, message S z p.2)

def ShareCorrect : Prop := ∀ z y x,
  C.share (z,W.pk z y,message S z x) = List.ofFn (S.enc z ((P z).share y x))

def EncryptCorrect : Prop := ∀ z x (k : Bits (bits z)) (t : Bits (S.coins z).length),
  C.encrypt (((z,message S z x),List.ofFn k),List.ofFn t) =
    W.ct z ((P z).enc ((S.key z).symm k) x ((S.coins z).run t).value)

noncomputable def sampleKey (b : Bool) (z : Nat) : PMF Word :=
  (toss (S.pairs z).length).bind fun t ↦
  (toss (S.pairs z).length).bind fun u ↦
  (toss (bits z)).map fun k ↦
    let p := C.pair (z,t)
    let y := (C.pair (z,u)).1
    join (join (p.1,y),if b then C.share (z,y,p.2) else k)

noncomputable def sampleRoot (b : Bool) (z : Nat) : PMF Word :=
  (toss (S.pairs z).length).bind fun t ↦
  (toss (bits z)).map fun k ↦
    let p := C.pair (z,t)
    join (p.1,if b then p.2 else k)

noncomputable def sampleCipher (z : Nat) (x : Word) : PMF Word :=
  (toss (bits z)).bind fun k ↦
  (toss (S.coins z).length).map fun t ↦ C.encrypt (((z,x),k),t)

end Proofs.BeeKEM.Security.PPT
