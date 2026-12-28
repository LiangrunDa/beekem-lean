module

public import Proofs.BeeKEM.PPT.Correct

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret Oracle
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Single.Meter (challenge serve)

variable {P : Nat → Suite} {bits : Nat → Nat}
    {S : Setup P bits} {E : CTEncoding P} {a : CipherTests P} {f : Prepare} {g : Finish}

private theorem messages_valid (S : Setup P bits) (a : CipherTests P)
    (z : Nat) (t : Bits (width a z)) :
    (valid S z (messages S a z t).1 && valid S z (messages S a z t).2) = true := by
  cases h : ((a z).read t).value with
  | none => simp [messages, h, valid_message]
  | some c => cases hc : c.value <;> simp [messages, h, hc, valid_message]

private theorem cipher_step (ok : CipherCorrect S E a f g) (z : Nat) (b : Bool)
    (t : Bits (width a z)) (y : (P z).DK × (P z).Coins) :
    (a z).run (fun c w ↦ (serve c (challenge b w.1 w.2)).value) (t,y) =
      g (z,(f (z,List.ofFn t)).2,E z ((P z).enc y.1
        (unpack S z (if b then (messages S a z t).2 else (messages S a z t).1)) y.2)) := by
  rw [ok.reply]
  cases h : ((a z).read t).value with
  | none => simp [RandomBits.Program.run, verdict, h]
  | some c =>
    cases hc : c.value with
    | stop => simp [RandomBits.Program.run, verdict, serve, h, hc]
    | ask =>
      cases b <;> simp [RandomBits.Program.run, verdict, messages, serve, challenge, h, hc,
        unpack_message]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

theorem cipher_accept (ok : CipherCorrect S E a f g) (z : Nat) (b : Bool) :
    ((IdealSecret.uniform (a z).width).prod ((S.S z).keys.prod (S.S z).coins)).real
      {x | (a z).run (fun c w ↦ (serve c (challenge b w.1 w.2)).value) x = true} =
    (lrGame (valid S) (encrypt S E) (pick (width a) f) (answer g) b z true).toReal := by
  let : Countable (P z).DK := (S.key z).injective.countable
  refine (tape_first (a z) ((S.S z).keys.prod (S.S z).coins)
    (fun b c w ↦ (serve c (challenge b w.1 w.2)).value) b).trans ?_
  rw [lrGame, pick, toss, width, PMF.bind_map, PMF.bind_map]
  apply congrArg (fun d : PMF Bool ↦ (d true).toReal)
  apply congrArg (PMF.bind _)
  funext t
  dsimp only [Function.comp]
  erw [ok.request z t]
  rw [ite_eq_left (messages_valid S a z t), encrypt, PMF.bind_map, PMF.map]
  apply congrArg (PMF.bind _)
  funext y
  exact congrArg PMF.pure (cipher_step ok z b t y)

theorem cipher_small (ok : CipherCorrect S E a f g)
    (h : GameSmall (lrGame (valid S) (encrypt S E) (pick (width a) f) (answer g))) :
    CipherSmall S a := by
  unfold CipherSmall RandomBits.cipherGap RandomBits.Program.gap Atomic.gap
  simp only [cipher_accept ok]
  exact h

end Proofs.BeeKEM.Security.PPT
