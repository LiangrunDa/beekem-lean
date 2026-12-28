module

public import Proofs.BeeKEM.PPT.Frontier.ArchiveView

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Select.Meter (input approved release approved_value release_value)
open IdealSecret (Bits)
open TreeStack (bits_list)

def checkArchive (bk ps : Word) : Bool := (list ps).all (knownKey bk)

def openArchive (fill bk ps : Word) : Word :=
  encList encBits ((list ps).map fun w ↦ pair w (lookupKey fill bk w))

variable (B : Builder)

def compromiseOut (pki fill bk : Word) (k : Nat) (st : Word) (x : Nat) : Word :=
  let s := left st
  let ps := archivedKeys pki k s x
  let snap := reportWord B s x (openArchive fill bk ps)
  outcome st 0 (inboxView s x) (proceed (checkArchive bk ps) (labelWord 5 snap))

variable (S : Setup P bits) (W : Wire P) (z Q : Nat)
    (fill : (P z).SK) (bk : Select.Book (P z))

theorem checkArchive_value (ps : List (P z).PK) :
    checkArchive (bookCode S W z bk) (encList encBits (ps.map (W.pk z))) =
      (approved bk ps).value := by
  simp only [checkArchive, bits_list, List.all_map, Function.comp_def, knownKey_value,
    approved_value]

theorem openArchive_value (ps : List (P z).PK) :
    openArchive (message S z fill) (bookCode S W z bk) (encList encBits (ps.map (W.pk z))) =
      bookCode S W z (release fill bk ps).value := by
  simp only [openArchive, bits_list, List.map_map, Function.comp_def, lookupKey_value]
  simp only [List.map_map, Function.comp_def, bookCode, release_value, pairCode]

theorem compromiseOut_value {h : Nat} (R : Mask M Q) (hh : 0 < h)
    (C : Wide.Meter.Cache (P z) M Q h) (limit : Nat) (t : Nat → Bits (bits z))
    (value : Public.Root (User M) (P z) → Bits (bits z)) (k : Nat)
    (s : Public.State (User M) (P z)) (x : User M) (le : Public.boundary s.1 ≤ Q+2) :
    compromiseOut B (publicCode W z (input R fill bk C hh).initial)
        (message S z fill) (bookCode S W z bk) k (stateCode W z Q s) x.val =
      resultCode S W z Q (hostCall (Guarded.session R hh fill bk C limit t value) k s
        (.compromise x)) := by
  simp only [compromiseOut, stateCode, left_pair, archivedKeys_value W z Q _ k s.1 x le,
    openArchive_value, checkArchive_value, reportWord_value B S W z Q _ _ _ le,
    inboxView_value, hostCall, Guarded.session, Select.Meter.step, Varying.Meter.reply, resultCode]
  have retained : (input R fill bk C hh).retained s.1 k x =
      Levels.Redact.publicKeys (input R fill bk C hh).initial k s.1 x := by
    cases s.1 <;> rfl
  rw [retained, proceed]
  split <;> rfl

@[fun_prop] theorem checkArchive_time {bk ps : A → Word}
    (hbk : ComputableInPolyTime bk enc encBits) (hps : ComputableInPolyTime ps enc encBits) :
    ComputableInPolyTime (fun arg ↦ checkArchive (bk arg) (ps arg)) enc encBool := by
  have key := ComputableInPolyTime.snd encBits encBits
  have book := ComputableInPolyTime.fst encBits encBits
  exact allWith (knownKey_time book key) hbk ((Decoder.list Decoder.bits).computableInPolyTime.comp hps)

@[fun_prop] theorem openArchive_time {fill bk ps : A → Word}
    (hfill : ComputableInPolyTime fill enc encBits) (hbk : ComputableInPolyTime bk enc encBits)
    (hps : ComputableInPolyTime ps enc encBits) :
    ComputableInPolyTime (fun arg ↦ openArchive (fill arg) (bk arg) (ps arg)) enc encBits := by
  have p := ComputableInPolyTime.fst enc encBits
  have key := ComputableInPolyTime.snd enc encBits
  have row := pair_time key (lookupKey_time (hfill.comp p) (hbk.comp p) key)
  exact (mapWith row id' ((Decoder.list Decoder.bits).computableInPolyTime.comp hps)).of_enc_eq fun _ ↦ rfl

@[fun_prop] theorem compromiseOut_time {pki fill bk st : A → Word} {k x : A → Nat}
    (hpki : ComputableInPolyTime pki enc encBits) (hfill : ComputableInPolyTime fill enc encBits)
    (hbk : ComputableInPolyTime bk enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hst : ComputableInPolyTime st enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun arg ↦ compromiseOut B (pki arg) (fill arg) (bk arg) (k arg) (st arg)
    (x arg)) enc encBits := by
  unfold compromiseOut
  fun_prop

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
