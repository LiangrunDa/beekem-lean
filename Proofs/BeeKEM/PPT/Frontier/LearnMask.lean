module

public import Proofs.BeeKEM.PPT.Frontier.LitFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Common.Pack (Labeling)

variable {M Q h k : Nat}

def allowed (Q k : Nat) (x : Transcript (User M)) : Mask M Q where
  initial b := Labeling.permitted (q := Q) k x (.inl b)
  row j := Labeling.permitted k x (.inr j)

def allowedCode (M Q k : Nat) (tr : Word) : MaskCode :=
  Inspect.flatMask M Q (Inspect.allowBit M Q k (left (right tr)))

theorem allowed_value (Q k : Nat) (x : Transcript (User M)) :
    allowedCode M Q k (reportCode Q x) = maskBits (allowed Q k x) := by
  rw [allowedCode, reportCode, right_pair, left_pair]
  exact Prod.ext (bitTab_value (fun b ↦ Inspect.allowBit_value (Q := Q) k x (.inl b)))
    (bitTab_value (fun j ↦ Inspect.allowBit_value k x (.inr j)))

@[fun_prop] theorem allowed_time {A : Type} {enc : A ↪ Word}
    {M Q k : A → Nat} {tr : A → Word}
    (hm : ComputableInPolyTime M enc encUnary) (hq : ComputableInPolyTime Q enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (ht : ComputableInPolyTime tr enc encBits) :
    ComputableInPolyTime (fun y ↦ allowedCode (M y) (Q y) (k y) (tr y)) enc maskEncoding := by
  have a := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have log := left_time (right_time (ht.comp a))
  exact Inspect.flatMask_time hm hq
    (Inspect.allowBit_time (hm.comp a) (hq.comp a) (hk.comp a) log j)

theorem sub_allowed_iff {F : Mask M Q} {x : Transcript (User M)} :
    Neighborhood.Sub F (allowed Q k x) ↔ F.OutsideWallet x.log k := by
  rw [Labeling.wallet_iff_permitted]
  constructor
  · rintro sub (b | j)
    · exact sub.1 b
    · exact sub.2 j
  intro ok
  exact ⟨fun b ↦ ok (.inl b), fun j ↦ ok (.inr j)⟩

theorem allowed_safe (Q k : Nat) (x : Transcript (User M)) :
    (allowed Q k x).OutsideWallet x.log k :=
  sub_allowed_iff.mp ⟨fun _ ↦ id, fun _ ↦ id⟩

variable {hh : 0 < h} {i : Wide.Slot Q} {x y : Transcript (User M)}

theorem allowed_covers (run : Replay.RealLog Q hh k x) (hit : Screen.Accept k i.val x) :
    Online.Covers (allowed Q k x) hh k i x ↔ Online.Cuts.Full hh k i x := by
  rw [Online.Covers, and_iff_right (allowed_safe Q k x), sub_allowed_iff, Online.Cuts.Full,
    TracePlan.full_iff hh, and_iff_right (run.ready hit)]

theorem allowed_covers_of_eq (run : Replay.RealLog Q hh k x) (hit : Screen.Accept k i.val x)
    (same : allowed Q k x = allowed Q k y) :
    Online.Covers (allowed Q k y) hh k i x ↔ Online.Cuts.Full hh k i x := by
  rw [← same, allowed_covers run hit]

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Training
