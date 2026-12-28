module

public import Proofs.BeeKEM.PPT.Frontier.Codec
public import Proofs.BeeKEM.PPT.SamplerLaw
public import Proofs.BeeKEM.PPT.Reduction

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle Oracle.RandomBits

variable {P : Nat → Suite} {bits m q r : Nat → Nat}
    {S : Setup P bits} {W : Wire P} {C : Local}

structure Algorithms (S : Setup P bits) (W : Wire P) (C : Local) : Prop where
  time : LocalTime C
  keys : PairCorrect S W C
  share : ShareCorrect S W C
  encrypt : EncryptCorrect S W C

def KeyBody (E : KeyEncoding P) (v : Programs (fun z ↦ Atomic.Key (P z))) : Prop :=
  ∃ f : Nat → PPT.Reader, Reads v f ∧ ∀ k, KeyCorrect E (atIndex v k) (f k)

def RootBody (E : RootEncoding P bits) (v : Programs (fun z ↦ Atomic.Output (P z) (bits z))) : Prop :=
  ∃ f : Nat → PPT.Reader, Reads v f ∧ ∀ k, RootCorrect E (atIndex v k) (f k)

def CipherBody (S : Setup P bits) (E : CTEncoding P)
    (v : Programs (fun z ↦ Atomic.Cipher (P z))) : Prop :=
  ∃ f g, Sends v f g ∧ ∀ k, CipherCorrect S E (atIndex v k) (f k) (g k)

theorem bounded {p : Nat → Nat} (time : ComputableInPolyTime p encUnary encUnary) :
    PolyBound p := by
  obtain ⟨d,hd⟩ := time.polynomiallyBounded
  exact ⟨d, Filter.eventually_atTop.mp hd⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def HKR (S : Setup P bits) (W : Wire P) : Prop :=
  ComputationallyIndistinguishable (keyLaw S (Wire.keyInput S W frame) true)
    (keyLaw S (Wire.keyInput S W frame) false)

def Root (S : Setup P bits) (W : Wire P) : Prop :=
  ComputationallyIndistinguishable (rootLaw S (W.rootInput bits frame) true)
    (rootLaw S (W.rootInput bits frame) false)

def SingleCPA (S : Setup P bits) (W : Wire P) : Prop :=
  Frontier.CPA (valid S) (PPT.encrypt S W.ciphertext)

variable (size : Sizes S m q r) (alg : Algorithms S W C)
include size alg

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem key_windows {v : Programs (fun z ↦ Atomic.Key (P z))}
    (secure : HKR S W) (exec : KeyBody (Wire.keyInput S W frame) v) :
    WindowSmall q (fun z k ↦ keyGap (S.S z).pairs (S.S z).keys (v z k)) := by
  obtain ⟨f,time,correct⟩ := exec
  have sample : Samplers (keyLaw S (Wire.keyInput S W frame)) :=
    fun b ↦ ⟨drawKey S C b,draw_key_time size.secret size.pairs alg.time b,
      fun z ↦ (draw_key_law S C b z).trans (sample_key frame alg.keys alg.share b z)⟩
  have u := read_uniform secure (bounded size.queries) sample time
  convert u using 1
  funext z k
  change keyGap _ _ (atIndex v k z) = _
  unfold keyGap Program.gap Atomic.gap
  rw [key_accept (S := S) (correct k) z true, key_accept (S := S) (correct k) z false]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem root_windows {v : Programs (fun z ↦ Atomic.Output (P z) (bits z))}
    (secure : Root S W) (exec : RootBody (W.rootInput bits frame) v) :
    WindowSmall q (fun z k ↦ outputGap (S.S z).pairs (S.e z) (v z k)) := by
  obtain ⟨f,time,correct⟩ := exec
  have sample : Samplers (rootLaw S (W.rootInput bits frame)) :=
    fun b ↦ ⟨drawRoot S C b,draw_root_time size.secret size.pairs alg.time b,
      fun z ↦ (draw_root_law S C b z).trans (sample_root frame alg.keys b z)⟩
  have u := read_uniform secure (bounded size.queries) sample time
  convert u using 1
  funext z k
  change outputGap _ _ (atIndex v k z) = _
  unfold outputGap Program.gap Atomic.gap
  rw [root_accept (S := S) (correct k) z true, root_accept (S := S) (correct k) z false]

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK] in
theorem cipher_windows {v : Programs (fun z ↦ Atomic.Cipher (P z))}
    (secure : SingleCPA S W) (exec : CipherBody S W.ciphertext v) :
    WindowSmall q (fun z k ↦ cipherGap (S.S z).keys (S.S z).coins (v z k)) := by
  obtain ⟨f,g,time,correct⟩ := exec
  have enc : Encryption (valid S) (PPT.encrypt S W.ciphertext) :=
    ⟨drawCipher S C,draw_cipher_time size.secret size.coins alg.time,
      fun z x hx ↦ (draw_cipher_law S C z x).trans (sample_cipher alg.encrypt z x hx)⟩
  have u := send_uniform secure (bounded size.queries) enc time correct
  convert u using 1
  funext z k
  change cipherGap _ _ (atIndex v k z) = _
  unfold cipherGap Program.gap Atomic.gap
  rw [cipher_accept (correct k) z true, cipher_accept (correct k) z false]

end Proofs.BeeKEM.Security.PPT.Frontier
