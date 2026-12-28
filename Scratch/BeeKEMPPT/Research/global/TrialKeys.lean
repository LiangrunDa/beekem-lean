import Scratch.BeeKEMPPT.Research.global.TrialOverlay
import Proofs.BeeKEM.PPT.Frontier.Issue

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def slips (S : Setup P bits) (m q r : ℕ → ℕ) (z : ℕ) (ω : Word) (i j x : ℕ) :=
  fetch (Wide.count (m z) (q z) (Varying.height q z)) (q z) (Varying.height q z)
    (bits z) (S.pairs z).length (S.coins z).length (r z) ω i j x

def keyAt (z : ℕ) (ω pairs : Word) (i j : ℕ) :=
  if j < Varying.height q z then Fields.get pairs (focusId (m z) (q z) (Varying.height q z) i j)
  else
    let k := p.program.pair (z,(slips S m q r z ω i 0 0).2.1.2)
    Fields.pair k.1 k.2

def tagAt (z : ℕ) (ω : Word) (i : ℕ) :=
  p.program.pair (z,(slips S m q r z ω i 0 0).2.1.1)

def labels (z i : ℕ) (ω Q : Word) :=
  tab (q z+1) fun j ↦ if j = i then Q else (tagAt p z ω j).1

def client (S : Setup P bits) (m q r : ℕ → ℕ) (z : ℕ) (ω : Word) :=
  (slips S m q r z ω 0 0 0).1.1

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (j : Wide.Slot (q z)) (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))

theorem slips_value (l : Fin (Varying.height q z)) (k : Fin (Wide.count (m z) (q z) (Varying.height q z))) :
    slips S m q r z (join S z a w) j.val l.val k.val = fields a w j l k :=
  fetch_join S z a w j l k

theorem first_value :
    slips S m q r z (join S z a w) j.val 0 0 =
      fields a w j ⟨0, Varying.positive q z⟩ ⟨0,by simp [Wide.count]⟩ :=
  slips_value z a w j ⟨0, Varying.positive q z⟩ ⟨0, by simp [Wide.count]⟩

theorem keyAt_value (l : ℕ) :
    keyAt p z (join S z a w) (poolCode S W z x) j.val l =
      pairCode S W z (localKeys S z w x j l) := by
  by_cases lt : l < Varying.height q z
  · rw [keyAt, ite_eq_left lt, poolCode, localKeys, dite_eq_left lt,
      ← focus_id (m z) j ⟨l,lt⟩, get_arr]
  · simp only [keyAt, ite_eq_right lt, first_value, fields, localKeys, pairCode]
    rw [p.good.keys z (w.1.2 j).1.2, dite_eq_right lt]
    rfl

theorem tagAt_value :
    tagAt p z (join S z a w) j.val =
      (W.pk z (Record.Original.pair S z (w.1.2 j).1.1).1,
        message S z (Record.Original.pair S z (w.1.2 j).1.1).2) := by
  simp only [tagAt, first_value, fields]
  exact p.good.keys z _

theorem labels_value (Q : (P z).PK) :
    labels p z j.val (join S z a w) (W.pk z Q) = publicCode W z (tags S z j w Q) := by
  apply tab_eq
  intro i
  simp only [tagAt_value, Record.Original.tags, Fin.val_inj]
  split <;> rfl

theorem client_value : client S m q r z (join S z a w) = List.ofFn a := by
  exact congrArg (fun v ↦ v.1.1) (first_value z a w 0)

end

section
variable {A : Type} {enc : A ↪ Word} {z i j x : A → ℕ} {ω pairs Q : A → Word}

include p in
theorem slips_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ slips S m q r (z a) (ω a) (i a) (j a) (x a)) enc TrialTape.code :=
  fetch_time p p.size.height hz hw hi hj hx

theorem keyAt_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ keyAt p (z a) (ω a) (pairs a) (i a) (j a)) enc encBits := by
  have h := p.size.height.comp hz
  have ix := focusId_time (p.size.members.comp hz) (p.size.queries.comp hz) h hi hj
  have y := slips_time p hz hw hi (.const 0) (.const 0)
  have k := p.good.time.pair.comp (hz.prod y.snd'.fst'.snd')
  exact (unary_lt' hj h).ite_decide (get_time hr ix) (pair_time k.fst' k.snd')

theorem tagAt_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ tagAt p (z a) (ω a) (i a)) enc (encProd encBits encBits) :=
  p.good.time.pair.comp (hz.prod (slips_time p hz hw hi (.const 0) (.const 0)).snd'.fst'.fst')

theorem labels_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hw : ComputableInPolyTime ω enc encBits)
    (hQ : ComputableInPolyTime Q enc encBits) :
    ComputableInPolyTime (fun a ↦ labels p (z a) (i a) (ω a) (Q a)) enc encBits := by
  refine tab_time (unary_add' (p.size.queries.comp hz) (.const 1)) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact (j.decide_eq' (hi.comp b)).ite_decide (hQ.comp b)
    (tagAt_time p (hz.comp b) (hw.comp b) j).fst'

include p in
theorem client_time (hz : ComputableInPolyTime z enc encUnary) (hw : ComputableInPolyTime ω enc encBits) :
    ComputableInPolyTime (fun a ↦ client S m q r (z a) (ω a)) enc encBits :=
  (slips_time p hz hw (.const 0) (.const 0) (.const 0)).fst'.fst'

end

#print axioms keyAt_value
#print axioms labels_value
#print axioms labels_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
