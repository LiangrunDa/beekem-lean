module

public import Proofs.BeeKEM.PPT.Frontier.LearnBits
public import Proofs.BeeKEM.PPT.Frontier.LearnMask
public import Proofs.BeeKEM.PPT.Frontier.LearnRun
public import Proofs.BeeKEM.PPT.Frontier.LearnStage
public import Proofs.BeeKEM.PPT.Frontier.LearnView

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Training

variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

abbrev Players (P : Nat → Suite) (bits m q r : Nat → Nat) :=
  ∀ z, Nat → Fin (Phase.Private.count r z) → Derived.Tagged (P z) (bits z) (m z) (q z)

abbrev Draws (S : Setup P bits) (m q : Nat → Nat) (z : Nat) := Fin (2 ^ width S m q z)

def shadow (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (b : Bool)
    (j : Draws S m q z) : Transcript (User (m z)) :=
  let s := side S m q z j
  (Levels.firstTree (blank (m z) (q z)) (pos z) (flavor S flex z) (S.fill z) k
    (X z k a) (S.pad z) s.1.1.1).eval
    (ReadTree.cut (FlexEnd.At.cut i b) (Position.extend s.1.1.2 (S.pad z)))

abbrev QueryCode := Card × Bool × Word
def queryEnc := encProd cardEncoding (encProd encBool encBits)

structure Trains (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) where
  run : QueryCode → Word
  time : ComputableInPolyTime run queryEnc encBits
  value : ∀ (t : Seat m q r) (b : Bool) (j : Draws S m q t.z),
    run (card t,b,List.ofFn ((rank _).symm j)) =
      reportCode (q t.z) (shadow S flex X t.z t.k t.a t.i b j)

def empty (M Q : Nat) : ProfileCode :=
  Moving.startTable Q (bitTab (M+1) fun _ ↦ false)

theorem empty_eq (M Q : Nat) : empty M Q = profileCode (blank M Q) :=
  Prod.ext (Prod.ext (bitTab_value fun _ ↦ rfl) (bitTab_value fun _ ↦ rfl)) (tab_eq fun _ ↦ rfl)

def query (p : Inputs S W m q r) (flex : Bool) (run : Cell × ProfileCode → Word)
    (x : QueryCode) : Word :=
  let z := x.1.1.1.1
  let i := x.1.2
  let src := p.reserve.read (z,ofBits x.2.2)
  let w := view flex (H z) i src
  let a : Cell := ((x.1,0),(i,x.2.1),w)
  run (a,empty (m z) (q z))

theorem query_time (p : Inputs S W m q r) (flex : Bool)
    {run : Cell × ProfileCode → Word}
    (time : ComputableInPolyTime run (encProd cellEnc profileEncoding) encBits) :
    ComputableInPolyTime (query p flex run) queryEnc encBits := by
  have a := ComputableInPolyTime.fst cardEncoding (encProd encBool encBits)
  have y := ComputableInPolyTime.snd cardEncoding (encProd encBool encBits)
  have z := a.fst'.fst'.fst'
  have M := p.size.members.comp z
  have Q := p.size.queries.comp z
  have s := p.reserve.time.comp (z.prod (bitsToNat.comp y.snd'))
  have w := view_time flex (p.size.height.comp z) a.snd' s
  have input := (a.prod (.const (encOut := encUnary) 0)).prod ((a.snd'.prod y.fst').prod w)
  have initial := Moving.startTable_time Q (bitTab_time (f := fun _ _ ↦ false) (unary_add' M (.const 1)) (.const false))
  exact time.comp (input.prod initial)

def sit (t : Seat m q r) (b : Bool) : Seat m q r := ⟨t.z,t.k,t.a,t.i,t.i,b⟩

theorem query_value (p : Inputs S W m q r) (flex : Bool) (run : Cell × ProfileCode → Word)
    (t : Seat m q r) (b : Bool) (j : Draws S m q t.z) :
    query p flex run (card t,b,List.ofFn ((rank _).symm j)) =
      run (Fields.Layers.address (L := fun _ ↦ 1) (sit t b) 0
          (view flex (H t.z) t.i.val (p.reserve.code t.z (side S m q t.z j))),
          profileCode (blank (m t.z) (q t.z))) := by
  have src := p.reserve.value t.z (j.cast (width_pow S m q t.z))
  simp only [query,Fields.Layers.card,rank_word,Equiv.apply_symm_apply,empty_eq]
  rw [show p.reserve.read (t.z,j.val) = _ from src]
  rfl

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
