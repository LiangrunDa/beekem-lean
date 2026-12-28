module

public import Proofs.BeeKEM.PPT.Frontier.TallyPlay

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Neighborhood (Coord)
open Copies

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {σ : Nat → Type} {T : Phase.Private.Tagged P bits m q σ r}

private def supply (x : Layers.Cell × ProfileCode) : Layers.Cell × ProfileCode :=
  ((x.1.1,x.1.2.1,insertTag x.1.2.1.1 x.1.2.2),x.2)

private theorem supply_time :
    ComputableInPolyTime supply (encProd Layers.cellEnc profileEncoding)
      (encProd Layers.cellEnc profileEncoding) := by
  have cell := ComputableInPolyTime.fst Layers.cellEnc profileEncoding
  have rows := ComputableInPolyTime.snd Layers.cellEnc profileEncoding
  have pos := cell.snd'.fst'
  exact (cell.fst'.prod (pos.prod (insertTag_time pos.fst' cell.snd'.snd'))).prod rows

theorem compiled {p : Inputs S W m q r} (b : Boxes p)
    (client : FlexClient (channel S W m) W T) (bit : Bool) :
    ∃ f : ((Nat × Nat) × Word) × Word → Bool,
      ComputableInPolyTime f (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool ∧
      ∀ (z k : Nat), 1 ≤ k → k ≤ q z + 2 → ∀ (c : Coord (m z) (q z))
        (t : Fin (Phase.Private.count r z)) (j l : Training.Draws S m q z) (w : Batch.Pair (P z)),
        f (((z,pack m q z k (finSumFinEquiv c).val),pairCode S W z w),
          toss (auxIndex S m q r z t j l)) =
        replay (fun ids ↦ ((T z t).value ids).value) (Varying.positive q z) c
          (S.enc z) (S.fill z) k (S.pad z) bit (finSumFinEquiv c).val
          (put (Training.side S m q z j) (location (Varying.positive q z) c) w)
          (Training.side S m q z l) := by
  obtain ⟨g,time,play⟩ := playback b client
  refine ⟨body p b bit (g ∘ supply),body_time p b bit (time.comp supply_time),?_⟩
  intro z k lo hi c t j l w
  let d := (finSumFinEquiv c).val
  let hh := Varying.positive q z
  let s := put (Training.side S m q z j) (location hh c) w
  let u := tableFor hh d s (Training.side S m q z l)
  obtain ⟨a,seat⟩ := seatIndex S m q r z t u
  have run := play z k lo hi t u a seat c bit s
  have off : (offset (q z) bit).val = (if bit then 0 else q z) := by cases bit <;> rfl
  simp only [body,unpack_pack m q z k (finSumFinEquiv c),aux_value,slotPut_value,
    slotIndex_value,slotPick_value,mixCode_value,Function.comp_apply,supply,insertTag_value]
  simp only [Layers.address,Layers.card,seat,off] at run
  exact congrArg (evaluate k) run

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Tally
