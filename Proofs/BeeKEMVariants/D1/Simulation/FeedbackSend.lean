module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackLayout

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Send

def here (s : Word) (y : ℕ) := Fields.get (Core.site s) y

def main (M Q : ℕ) (old new : Word) (count bytes : ℕ) :=
  let d := Core.decision new
  let x := D1Logic.uid (right d)
  Serial.heads x count (Local.links M (here old x)) ++
    1 :: Serial.details M Q (Core.counter old) (Core.db old) (left (Core.ledger old))
      (left (Core.ledger new)) d bytes

def born (old new : Word) :=
  let x := D1Logic.uid (Core.decision new)
  decide (Local.serial (here old x) < Local.serial (here new x))

def note (M Q : ℕ) (old new : Word) :=
  let d := Core.decision new
  let x := D1Logic.uid d
  let sig := Signal.message M Q (left (Core.ledger old)) (left (Core.ledger new)) d x
  let u := here old x
  Serial.heads x (Local.serial u) (Local.pending M u sig) ++ [0]

def tell (g : Labels) (M Q z p : ℕ) (seed old new reply : Word) :=
  let tag := D1Logic.kind (Core.decision new)
  if tag = 2 then
    let data := payload p reply
    Frame.write g z seed (Core.counter old) (main M Q old new (pubCount reply) data.length) data
  else if decide (tag = 3) && born old new then
    Frame.write g z seed (Core.counter old) (note M Q old new) []
  else []

def emit (g : Labels) (m t p : ℕ → ℕ) (args : Args) :=
  let z := Inspect.qTag args.1
  tell g (m z+1) (t z+1) z (p z) (left (right args.1)) (Core.page args.1)
    (Core.page args.2.1) args.2.2

def machine (g : Labels) (m t p : ℕ → ℕ) :=
  Core.channel Sites.engine m t (emit g m t p)

section Time
variable {X : Type} {e : X ↪ Word} {M Q j n z p : X → ℕ} {s u v w : X → Word}

@[fun_prop] theorem here_time (hu : ComputableInPolyTime u e encBits)
    (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun x ↦ here (u x) (j x)) e encBits := get_time (Core.site_time hu) hj

@[fun_prop] theorem main_time (hm : ComputableInPolyTime M e encUnary)
    (hq : ComputableInPolyTime Q e encUnary) (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) (hj : ComputableInPolyTime j e encUnary)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun x ↦ main (M x) (Q x) (u x) (v x) (j x) (n x)) e
      (encList encUnary) := by
  have d := Core.decision_time hv
  have x := D1Logic.uid_time (right_time d)
  have heads := Serial.heads_time x hj (Local.links_time hm (here_time hu x))
  exact listAppend' heads (cons' (.const 1) (Serial.details_time hm hq (Core.counter_time hu)
    (Core.db_time hu) (left_time (Core.ledger_time hu)) (left_time (Core.ledger_time hv)) d hn))

@[fun_prop] theorem born_time (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ born (u x) (v x)) e encBool := by
  have x := D1Logic.uid_time (Core.decision_time hv)
  exact unary_lt' (Local.serial_time (here_time hu x)) (Local.serial_time (here_time hv x))

@[fun_prop] theorem note_time (hm : ComputableInPolyTime M e encUnary)
    (hq : ComputableInPolyTime Q e encUnary) (hu : ComputableInPolyTime u e encBits)
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ note (M x) (Q x) (u x) (v x)) e (encList encUnary) := by
  have d := Core.decision_time hv
  have x := D1Logic.uid_time d
  have signal := Signal.message_time hm hq (left_time (Core.ledger_time hu))
    (left_time (Core.ledger_time hv)) d x
  have here := here_time hu x
  exact listAppend' (Serial.heads_time x (Local.serial_time here) (Local.pending_time hm here signal))
    (.const [0])

@[fun_prop] theorem tell_time (g : Labels) (hm : ComputableInPolyTime M e encUnary)
    (hq : ComputableInPolyTime Q e encUnary) (hz : ComputableInPolyTime z e encUnary)
    (hp : ComputableInPolyTime p e encUnary) (hs : ComputableInPolyTime s e encBits)
    (hu : ComputableInPolyTime u e encBits) (hv : ComputableInPolyTime v e encBits)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ tell g (M x) (Q x) (z x) (p x) (s x) (u x) (v x) (w x))
      e encBits := by
  have tag := D1Logic.kind_time (Core.decision_time hv)
  have data := payload_time hp hw
  have xs := main_time hm hq hu hv (pubCount_time hw) (length_bits.comp data)
  have j := Core.counter_time hu
  have issue := bool_and' (tag.decide_eq' (.const 3)) (born_time hu hv)
  exact (tag.decide_eq' (.const 2)).ite_decide (Frame.write_time g hz hs j xs data)
    (issue.ite (Frame.write_time g hz hs j (note_time hm hq hu hv) (.const [])) (.const []))

end Time

variable {p s : ℕ → ℕ} (g : Labels)

theorem emit_time (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (hp : ComputableInPolyTime p encUnary encUnary) :
    ComputableInPolyTime (emit g m t p) args encBits := by
  have x := ComputableInPolyTime.id' (encIn := encProd encBits (encProd encBits encBits))
  have z := Inspect.qTag_time x.fst'
  exact tell_time g (unary_add' (hm.comp z) (.const 1)) (unary_add' (ht.comp z) (.const 1))
    z (hp.comp z) (left_time (right_time x.fst')) (Core.page_time x.fst')
      (Core.page_time x.snd'.fst') x.snd'.snd'

theorem fast (hm : ComputableInPolyTime m encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (hp : ComputableInPolyTime p encUnary encUnary)
    (s : ℕ → ℕ) : (machine g m t p).feed.Fast s t :=
  Channel.fast _ _ _ (Core.channel_time Sites.engine Sites.time hm ht (emit_time g hm ht hp))

theorem secure {B : ℕ → Type} {V : Side.Family P bits m r B}
    (I : Inputs S W m t r) (hs : ComputableInPolyTime s encUnary encUnary)
    (h : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits I.program.pair I.program.share)
    (hp : ComputableInPolyTime p encUnary encUnary)
    (ok : Side.Uniform S W m t r V) : Side.Secure I s (machine g m t p).feed V :=
  Side.word_security I hs h (fast g I.size.members I.size.queries hp _) ok

end Send

end BeeKEMVariants.Dynamic.Feedback
