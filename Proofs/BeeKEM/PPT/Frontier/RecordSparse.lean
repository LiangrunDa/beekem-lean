module

public import Proofs.BeeKEM.PPT.Frontier.RecordSparseLaw
public import Proofs.BeeKEM.PPT.Frontier.MaskBits

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

namespace Sparse

private theorem read_first {n : Nat} (x : Bits n) :
    readBit (List.ofFn x) 0 = Registration.first x := by
  cases n with
  | zero => simp [readBit, Registration.first]
  | succ n => exact readBit_ofFn x 0

private def step : Step := fun x ↦
  let peers := right (right (right x.2))
  let values := right x.1.2
  decide (get peers 0 = get peers 1) &&
    decide (readBit (get values 0) 0 ≠ readBit (get values 1) 0)

private theorem step_time : StepTime step := by
  let head := encProd (encProd encUnary encUnary) encBits
  have peers := right_time (right_time (right_time (ComputableInPolyTime.snd head encBits)))
  have values := right_time (ComputableInPolyTime.fst head encBits).snd'
  have a := readBit_time.comp ((get_time values (.const 0)).prod (.const 0))
  have b := readBit_time.comp ((get_time values (.const 1)).prod (.const 0))
  exact bool_and' ((get_time peers (.const 0)).decide_eq' (get_time peers (.const 1)))
    (a.decide_ne b)

private theorem certificate (p : Inputs S W m q r) :
    KeyBatch p p.pairs (n := fun _ ↦ 2)
      (fun z _ _ s y _ d ↦ ⟨evaluate (Registration.first ∘ S.enc z) s y d,0⟩) := by
  refine ⟨step, step_time, ?_⟩
  intro z k a s y c d
  let peers := fun i ↦ W.pk z (y.peer i)
  let values := fun i ↦ List.ofFn (S.enc z (d i))
  have ps : right (right (right (localInput p.pairs W z a s y))) = arr peers := by
    simp only [localInput, publicInput, unpair_frame, right]
    rfl
  have ks : right (extras p z c d) = arr values := right_pair _ _
  have get0 (f : Fin 2 → Word) : get (arr f) 0 = f 0 := get_arr f 0
  have get1 (f : Fin 2 → Word) : get (arr f) 1 = f 1 := get_arr f 1
  rw [Bool.eq_iff_iff]
  simp only [step, ps, ks, get0, get1, peers, values, read_first,
    Bool.and_eq_true, decide_eq_true_eq, (W.pk z).injective.eq_iff, evaluate, Registration.ideal]
  rfl

def programs (S : Setup P bits) (q : Nat → Nat) : RandomBits.Programs (fun z ↦ Atomic.Key (P z)) :=
  RandomBits.programs (RandomBits.keySamples S.T S.T.pairs (fun _ ↦ 1) (Varying.height q)
    (fun _ ↦ 2)) fun z _ t ↦ single (Registration.first ∘ S.enc z) t.2.1 t.2.2

theorem body (p : Inputs S W m q r) :
    KeyBody (Wire.keyInput S W frame) (programs S q) :=
  ((certificate p).single (Q := fun _ ↦ 1) (.const 1) (.const 2)
    (fun _ ↦ by decide) (fun _ _ _ ↦ false)).compile

end Sparse

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem active_sparse (p : Inputs S W m q r) (hk : HKR S W) : Levels.Family.ActiveSparse S := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply (Registration.rate_iff S.enc S.S S.uniformKey (fun _ ↦ 0)).mp
  obtain ⟨ε,small,limit⟩ := key_windows p.size p.good hk (Sparse.body p)
  refine (small.add small).mono fun z ↦ ?_
  have law := RandomBits.key_law (μ := fun z ↦ (S.S z).pairs)
    (fun _ ↦ 1) (Varying.height q) (fun _ ↦ 2) S.law S.law.pairs z
  have bound := Sparse.bound (Registration.first ∘ S.enc z) (S.S z) (S.consistent z).pair law
  have one := ENNReal.ofReal_le_ofReal (limit z 1 le_rfl (RandomBits.Unary.rangePos q z))
  refine (ENNReal.ofReal_le_ofReal bound).trans ?_
  rw [two_mul]
  exact ENNReal.ofReal_add_le.trans (add_le_add one one)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records
