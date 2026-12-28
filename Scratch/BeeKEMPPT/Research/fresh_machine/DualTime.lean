import Scratch.BeeKEMPPT.Research.fresh_machine.LoopRun
import Scratch.BeeKEMPPT.Research.fresh_machine.DualInput
import Scratch.BeeKEMPPT.Research.global.TrialSpace
import Scratch.BeeKEMPPT.Research.global.TrialWatch
import Scratch.BeeKEMPPT.Research.global.TrialTurn

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Record Record.Original
open TrialTape (join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def bundle : Loop.Code Input where
  m x := m x.1
  q x := q x.1
  k x := x.2.1
  space x := TrialRun.space p x.1 x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1
  post x := x.2.2.2.2.2.2.2.1
  boot x :=
    clientInput x.1 (TrialRun.client S m q r x.1 x.2.2.2.1)
      (labels p x.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)
      (labelWord 0 (initial (m x.1) x.2.2.2.2.2.1))
  watch x := TrialRun.watch x.2.2.1
  play x := TrialRun.play p x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1
    x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2

set_option maxHeartbeats 550000 in
theorem fast : (bundle p).Time encoding := by
  have idt : ComputableInPolyTime id encoding encoding := id'
  unfold encoding at idt
  have z := idt.fst'
  have k := idt.snd'.fst'
  have i := idt.snd'.snd'.fst'
  have rest := idt.snd'.snd'.snd'
  have ω := rest.fst'
  have label := rest.snd'.fst'
  have pairs := rest.snd'.snd'.fst'
  have tail := rest.snd'.snd'.snd'
  have table := tail.fst'
  have post := tail.snd'.fst'
  have msg := tail.snd'.snd'.fst'
  have y := tail.snd'.snd'.snd'
  have m' := p.size.members.comp z
  refine ⟨m',p.size.queries.comp z,k,space_time p z ω pairs table msg,post,?_,?_,?_⟩
  · have r := labelWord_time (.const 0) (initial_time m' pairs)
    exact pair_time (unaryWord_time z) (pair_time (client_time p z ω)
      (pair_time (labels_time p z i ω label) r))
  · have h := ComputableInPolyTime.fst (encProd encoding encBits) encBits
    exact watch_time (i.comp h.fst') h.snd' (ComputableInPolyTime.snd (encProd encoding encBits) encBits)
  let u := encProd (encProd encoding encBool) encBits
  have h := ComputableInPolyTime.fst u encBits
  have b := h.fst'.fst'
  exact play_time p (z.comp b) (i.comp b) (ω.comp b) (pairs.comp b) (table.comp b) (post.comp b)
    (msg.comp b) (k.comp b) (y.comp b) h.fst'.snd' h.snd' (ComputableInPolyTime.snd u encBits)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual
