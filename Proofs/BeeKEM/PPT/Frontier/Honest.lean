module

public import Proofs.BeeKEM.PPT.Frontier.Batch
public import Proofs.BeeKEM.PPT.Frontier.WrapRead
public import Proofs.BeeKEM.Security.PhaseCostPruneActual
public import Proofs.BeeKEM.Security.OracleRoundTripGap

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live.Phase.Learning.Meter (Generator)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle Oracle.RandomBits

variable {P : Nat → Suite} {bits m q r : Nat → Nat}
    {S : Setup P bits} {W : Wire P}

abbrev RoundCheck := ((Nat × Word) × Word) × Word → Bool

def RoundCheckTime (check : RoundCheck) : Prop :=
  ComputableInPolyTime check (encProd (encProd (encProd encUnary encBits) encBits) encBits) encBool

def RoundCheckCorrect (S : Setup P bits) (W : Wire P) (check : RoundCheck) : Prop :=
  ∀ z k c x, check (((z,List.ofFn (S.enc z k)),W.ct z c),message S z x) = true ↔
    (P z).dec k c ≠ some x

private def roundStep (C : Local) (check : RoundCheck) : Step := fun a ↦
  let z := a.1.1.1
  let key := (unpair a.1.2).2
  let sample := unpair a.2
  let msg := (unpair sample.1).2
  let ct := C.encrypt (((z,msg),key),sample.2)
  check (((z,key),ct),msg)

variable {check : RoundCheck}

private theorem round_time {C : Local} (alg : LocalTime C) (time : RoundCheckTime check) :
    StepTime (roundStep C check) := by
  let header := encProd (encProd encUnary encUnary) encBits
  have pre := ComputableInPolyTime.fst header encBits
  have z := pre.fst'.fst'
  have key := (unpair_time.comp pre.snd').snd'
  have sample := unpair_time.comp (ComputableInPolyTime.snd header encBits)
  have msg := (unpair_time.comp sample.fst').snd'
  have ct := alg.encrypt.comp (((z.prod msg).prod key).prod sample.snd')
  unfold RoundCheckTime at time
  exact time.comp (((z.prod key).prod ct).prod msg)

private theorem round_value {C : Local} (alg : EncryptCorrect S W C)
    (ok : RoundCheckCorrect S W check) (z k : Nat) (a : Batch.Pair (P z))
    (t : IdealSecret.Bits (S.coins z).length) (y : OneKey.Meter.Input (P z)) :
    roundStep C check (((z,k),Wire.keyInput S W frame z y),
      frame (frame (W.pk z a.1,message S z a.2),List.ofFn t)) =
      (RoundTrip.test (S.e z) (a,((S.coins z).run t).value) y).value := by
  have key : (S.key z).symm (S.enc z y.tested) = y.tested := (S.key z).symm_apply_apply _
  simp only [roundStep, Wire.keyInput, unpair_frame]
  rw [alg z a.2 (S.enc z y.tested) t, key, Bool.eq_iff_iff, ok, RoundTrip.test_value]
  rfl

theorem auditor_body (p : Inputs S W m q r)
    (time : RoundCheckTime check) (ok : RoundCheckCorrect S W check) :
    KeyBody (Wire.keyInput S W frame) (RoundTrip.auditor S.T S.e) := by
  have work : KeyWork (p.pairs.both (Source.bits p.size.coins)) (Wire.keyInput S W frame)
      (fun z _ a ↦ RoundTrip.test (S.e z) (a.1,((S.coins z).run a.2).value)) :=
    ⟨roundStep p.program check, round_time p.good.time time,
      fun z k _ y ↦ round_value p.good.encrypt ok z k _ _ y⟩
  obtain ⟨f, run, value⟩ := work.compile
  refine ⟨f, ⟨run.count,run.body⟩, ?_⟩
  intro k z y t
  refine (value k z y t).trans ?_
  simp only [atIndex, RoundTrip.auditor, programs, Program.run]
  erw [Oracle.RandomBits.value, Oracle.RandomBits.value]
  rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem honest (p : Inputs S W m q r) (hk : HKR S W) (correct : Negligible S.error)
    (time : RoundCheckTime check) (ok : RoundCheckCorrect S W check) :
    Negligible S.honestError := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨ε, small, limit⟩ := key_windows p.size p.good hk (auditor_body p time ok)
  have diff : Negligible (fun z ↦ ENNReal.ofReal (RoundTrip.difference (S.S z) (S.e z))) := by
    refine (small.add small).mono fun z ↦ ?_
    have bound := RoundTrip.costed (S.S z) (S.e z) _
      (Generator.law_both _ _ (S.law.pairs z) (S.law.coins z))
    have one := ENNReal.ofReal_le_ofReal (limit z 1 le_rfl (Unary.rangePos q z))
    refine (ENNReal.ofReal_le_ofReal bound).trans ?_
    rw [two_mul]
    exact ENNReal.ofReal_add_le.trans (add_le_add one one)
  refine ((S.correct correct).add diff).mono fun z ↦ ?_
  rw [S.honest_eq]
  exact RoundTrip.transfer _ _

end Proofs.BeeKEM.Security.PPT.Frontier
