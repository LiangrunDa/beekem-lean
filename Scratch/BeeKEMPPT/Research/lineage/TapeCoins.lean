import Proofs.BeeKEM.PPT.Frontier.Deterministic
import Proofs.BeeKEM.Security.PhaseCostPruneActual
import Proofs.BeeKEM.PPT.SamplerLaw

namespace Proofs.BeeKEM.Security.PPT.Frontier.TapeCoins

open Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret
variable {P : Nat → Suite} {bits m q r : Nat → Nat} (S : Setup P bits) (W : Wire P)

abbrev suite (z : Nat) : Suite where
  PK := (P z).PK
  SK := (P z).SK
  DK := (P z).DK
  CT := (P z).CT
  Coins := Bits (S.coins z).length
  eqPK := (P z).eqPK
  share := (P z).share
  enc k x t := (P z).enc k x ((S.coins z).run t).value
  dec := (P z).dec

def setup : Setup (suite S) bits where
  K z := ⟨(S.K z).sk, (S.K z).symmetry⟩
  pairs := S.pairs
  coins z := ⟨(S.coins z).length, fun t ↦ ⟨t,1⟩⟩
  pointwise := S.pointwise
  e := S.e
  decode := S.decode
  parse := S.parse
  key := S.key
  inverseSteps := S.inverseSteps

def wire : Wire (suite S) := ⟨W.pk,W.ct⟩

def codec : CoinCodec (setup S) where
  code _ := ⟨List.ofFn,List.ofFn_injective⟩
  write := Prod.snd
  time := ComputableInPolyTime.snd encUnary encBits
  value _ _ := rfl

variable {C : Local} (alg : Algorithms S W C)
theorem algorithms (a : Algorithms S W C) : Algorithms (setup S) (wire S W) C :=
  ⟨a.time, a.keys, a.share, a.encrypt⟩

def inputs (a : Algorithms S W C) (s : Sizes S m q r) : Inputs (setup S) (wire S W) m q r :=
  ⟨⟨s.members,s.queries,s.privateBits,s.secret,s.pairs,s.coins⟩, C,algorithms S W a,codec S⟩

def boxes (a : Algorithms S W C) (s : Sizes S m q r) : Boxes (inputs S W a s) where
  encrypt := C.encrypt
  time := a.time.encrypt
  ok z x k t := by
    have eq := a.encrypt z x (S.enc z k) t
    simp only [Setup.enc, Equiv.symm_apply_apply] at eq
    exact eq

theorem honest : (setup S).honestError = S.honestError := rfl

theorem valid_iff (z : Nat) (w : Word) : valid S z w = true ↔ ∃ x, message S z x = w := by
  constructor
  · exact fun h ↦ ⟨unpack S z w, by simpa only [valid, beq_iff_eq] using h⟩
  · rintro ⟨x,rfl⟩
    exact valid_message S z x

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem hkr : HKR (setup S) (wire S W) ↔ HKR S W := Iff.rfl

include alg
omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).SK]

theorem cipher : PPT.encrypt (setup S) (wire S W).ciphertext = PPT.encrypt S W.ciphertext := by
  funext z w
  let u := message S z (unpack S z w)
  have loc : sampleCipher (setup S) C z u = sampleCipher S C z u := rfl
  rw [sample_cipher (algorithms S W alg).encrypt z u (valid_message S z _),
      sample_cipher alg.encrypt z u (valid_message S z _)] at loc
  have norm : unpack S z u = unpack S z w := unpack_message S z _
  have norm' : unpack (setup S) z u = unpack (setup S) z w := norm
  simp only [PPT.encrypt, norm, norm'] at loc
  exact loc

theorem singleCPA : SingleCPA (setup S) (wire S W) ↔ SingleCPA S W := by
  unfold SingleCPA
  rw [cipher S W alg]
  rfl

theorem play_sample {σ : Type} (z : Nat) (A : Stage σ) (b : Bool) :
    play (valid S z) (PPT.encrypt S W.ciphertext z) A b =
    play (valid S z) (sampleCipher S C z) A b := by
  unfold play
  apply congrArg (PMF.bind _)
  funext p
  split
  · rename_i ok
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    cases b
    · simp [Crypto.MessagePair.select, sample_cipher alg.encrypt z _ hl]
    · simp [Crypto.MessagePair.select, sample_cipher alg.encrypt z _ hr]
  · rfl

theorem cpa_sample :
    SingleCPA S W ↔ CPA (valid S) (sampleCipher S C) := by
  unfold SingleCPA CPA
  simp only [play_sample S W alg]

#print axioms play_sample
#print axioms cpa_sample
#print axioms boxes
#print axioms honest
#print axioms hkr
#print axioms singleCPA

end Proofs.BeeKEM.Security.PPT.Frontier.TapeCoins
