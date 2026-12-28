module

public import Proofs.BeeKEM.PPT.Frontier.CopyPlay
public import Proofs.BeeKEM.PPT.Frontier.CopySlot
public import Proofs.BeeKEM.PPT.Frontier.CopyPanel
public import Proofs.BeeKEM.PPT.Frontier.CopyBank
public import Proofs.BeeKEM.PPT.Frontier.CopyWindow
public import Proofs.BeeKEM.PPT.Frontier.CopyAux
public import Proofs.BeeKEM.PPT.Frontier.CopyStep

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Neighborhood (Coord)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {σ : Nat → Type} {D : Phase.Private.Original P bits m σ r}

def body (p : Inputs S W m q r) (b : Boxes p) (bit : Bool)
    (g : Layers.Cell × ProfileCode → Word) (x : ((Nat × Nat) × Word) × Word) : Bool :=
  let z := x.1.1.1
  let pos := unpack m q x.1.1
  let k := pos.1
  let a := pos.2
  let inp := aux p (z,x.2)
  let H := Varying.height q z
  let s := slotPut (m z) (q z) H a inp.2.1 x.1.2
  let j := slotIndex (m z) a
  let w := panel p b z j s
  let key := mixCode (m z) (q z) H a s inp.2.2
  let deck := seatWord inp.1 key
  let card : Layers.Card := (((z,k),deck),if bit then 0 else q z)
  let cell : Layers.Cell := ((card,0),(j,bit),w)
  evaluate k (g (cell,slotPick (m z) (q z) a))

theorem body_time (p : Inputs S W m q r) (b : Boxes p) (bit : Bool)
    {g : Layers.Cell × ProfileCode → Word}
    (time : ComputableInPolyTime g (encProd Layers.cellEnc profileEncoding) encBits) :
    ComputableInPolyTime (body p b bit g)
      (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool := by
  let front := encProd (encProd encUnary encUnary) encBits
  have req := ComputableInPolyTime.fst front encBits
  have tape := ComputableInPolyTime.snd front encBits
  have z := req.fst'.fst'
  have pos := (unpack_time p.size.members p.size.queries).comp req.fst'
  have k := pos.fst'
  have a := pos.snd'
  have inp := (aux_time p).comp (z.prod tape)
  have hm := p.size.members.comp z
  have hq := p.size.queries.comp z
  have hh := p.size.height.comp z
  have s := slotPut_time hm hq hh a inp.snd'.fst' req.snd'
  have j := slotIndex_time hm a
  have w := panel_time p b z j s
  have key := mixCode_time hm hq hh a s inp.snd'.snd'
  have deck := seatWord_time inp.fst' key
  have flag := ComputableInPolyTime.const (encIn := encProd front encBits) (encOut := encBool) bit
  have off := flag.ite (.const 0) hq
  have card := ((z.prod k).prod deck).prod off
  have cell := (card.prod (.const (encOut := encUnary) 0)).prod ((j.prod flag).prod w)
  exact evaluate_time k (time.comp (cell.prod (slotPick_time hm hq a)))

theorem compiled {p : Inputs S W m q r} (b : Boxes p)
    (client : RawClient (channel S W m) q D) (bit : Bool) :
    ∃ f : ((Nat × Nat) × Word) × Word → Bool,
      ComputableInPolyTime f (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool ∧
      ∀ (z k : Nat), 1 ≤ k → k ≤ q z + 2 → ∀ (c : Coord (m z) (q z))
        (t : Fin (Phase.Private.count r z)) (j l : Training.Draws S m q z) (w : Batch.Pair (P z)),
        f (((z,pack m q z k (finSumFinEquiv c).val),pairCode S W z w),
          toss (auxIndex S m q r z t j l)) =
        replay (D z t).value (Varying.positive q z) c (S.e z) (S.fill z) k (S.pad z) bit
          (finSumFinEquiv c).val
          (put (Training.side S m q z j) (location (Varying.positive q z) c) w)
          (Training.side S m q z l) := by
  obtain ⟨g,time,play⟩ := playback b client
  refine ⟨body p b bit g,body_time p b bit time,?_⟩
  intro z k lo hi c t j l w
  let d := (finSumFinEquiv c).val
  let hh := Varying.positive q z
  let s := put (Training.side S m q z j) (location hh c) w
  let u := tableFor hh d s (Training.side S m q z l)
  obtain ⟨a,seat⟩ := seatIndex S m q r z t u
  have run := play z k lo hi t u a seat c bit s
  have off : (offset (q z) bit).val = (if bit then 0 else q z) := by cases bit <;> rfl
  simp only [body,unpack_pack m q z k (finSumFinEquiv c),aux_value,slotPut_value,
    slotIndex_value,slotPick_value,panel_value,mixCode_value]
  simp only [Layers.address,Layers.card,seat,off] at run
  exact congrArg (evaluate k) run

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Copies
