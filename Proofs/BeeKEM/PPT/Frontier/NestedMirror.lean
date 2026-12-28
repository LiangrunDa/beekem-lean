module

public import Proofs.BeeKEM.PPT.Frontier.EndAccuracy
public import Proofs.BeeKEM.PPT.Frontier.InspectMirrorFlags

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Traffic

variable {A : Type} {enc : A ↪ Word} {M Q : Nat}

def mirrorTest (M Q d k : Nat) (dg log : Word) : Bool :=
  someBelow (Bands.Mirror.total M Q d) fun j ↦
    let a := mirCandidate M Q d j log
    coverBy M Q dg log a && walletOK Q k log a

theorem mirCandidate_serial {d : Nat} (j : Bands.Mirror.Index M Q d)
    (t : Transcript (User M)) (ok : Pack.Serial 1 t.log) :
    mirCandidate M Q d j.val (logCode t.log) = maskBits (Bands.Mirror.candidate t j) := by
  have row (i : Wide.Slot Q) :
      mirAt M Q d j.val (logCode t.log) i.val = (Bands.Mirror.candidate t j).row i := by
    have plain : allowed M Q d j.val (logCode t.log) i.val =
        (Bands.plain t (Bands.Mirror.readBook j)).row i := by
      rw [Bool.eq_iff_iff, Bands.plain_row _ ok]
      simp only [allowed, allBelow_iff, page_value, implies_iff, hasUpgrade_iff,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
    rw [mirAt, reversed_value, plain, Bands.Mirror.candidate_eq]
    cases Bands.Mirror.forward j <;> rfl
  exact Prod.ext (bitTab_value (mirInit_value j)) (bitTab_value row)

theorem mirrorTest_serial (d k : Nat) (t : Transcript (User M)) (ok : Pack.Serial 1 t.log)
    (h : DagBound Q t.dag) :
    mirrorTest M Q d k (dagCode Q t.dag) (logCode t.log) = true ↔ Bands.Mirror.Test d Q k t := by
  rw [mirrorTest, someBelow_iff, Bands.Mirror.Test, ← Bands.Mirror.fits_iff ok]
  refine exists_congr fun j ↦ ?_
  rw [mirCandidate_serial j t ok, Bool.and_eq_true, coverBy_iff t h, walletOK_iff]
  rfl

theorem mirrorTest_iff (d k : Nat) (t : Transcript (User M)) (ok : Phase.Learning.Replayed t)
    (h : DagBound Q t.dag) :
    mirrorTest M Q d k (dagCode Q t.dag) (logCode t.log) = true ↔ Bands.Mirror.Test d Q k t :=
  mirrorTest_serial d k t ok.serial h

@[fun_prop] theorem mirrorTest_time {m q k : A → Nat} {dg log : A → Word}
    (d : Nat) (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hd : ComputableInPolyTime dg enc encBits) (hl : ComputableInPolyTime log enc encBits) :
    ComputableInPolyTime (fun x ↦ mirrorTest (m x) (q x) d (k x) (dg x) (log x)) enc encBool := by
  have par := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have rows := unary_mul' (.const 2) (pageWidth_time d hm hq)
  have a := mirCandidate_time d (hm.comp par) (hq.comp par) j (hl.comp par)
  unfold mirrorTest
  refine someBelow_time rows ?_
  exact bool_and' (coverBy_time (hm.comp par) (hq.comp par) (hd.comp par) (hl.comp par) a)
    (walletOK_time (hq.comp par) (hk.comp par) (hl.comp par) a)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits}

def skipMirror (m q : Nat → Nat) (d : Nat) : EndClient.Code := fun x ↦
  !mirrorTest (m x.1.1) (q x.1.1) d x.1.2 (left x.2) (left (right x.2))

theorem skipMirror_fast (sz : Sizes S m q r) (d : Nat) : EndClient.Fast (skipMirror m q d) := by
  let src := encProd (encProd encUnary encUnary) encBits
  have self := ComputableInPolyTime.id' (encIn := src)
  have z := self.fst'.fst'
  exact bool_not.comp (mirrorTest_time d (sz.members.comp z) (sz.queries.comp z) self.fst'.snd'
    (left_time self.snd') (left_time (right_time self.snd')))

theorem skipMirror_serial (d z k : Nat) (t : Transcript (User (m z)))
    (ok : Pack.Serial 1 t.log) (h : DagBound (q z) t.dag) :
    (EndClient.test m q (skipMirror m q d) z k t).value = true ↔
      ¬ Bands.Mirror.Test d (q z) k t := by
  simp only [EndClient.test, skipMirror, reportCode, left_pair, right_pair, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, mirrorTest_serial d k t ok h]

theorem skipMirror_iff (d z k : Nat) (t : Transcript (User (m z)))
    (ok : Phase.Learning.Replayed t) (h : DagBound (q z) t.dag) :
    (EndClient.test m q (skipMirror m q d) z k t).value = true ↔
      ¬ Bands.Mirror.Test d (q z) k t :=
  skipMirror_serial d z k t ok.serial h

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
