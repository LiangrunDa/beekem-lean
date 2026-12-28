module

public import Proofs.BeeKEM.PPT.Frontier.PilotFlag

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Levels Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Layers (card cardEncoding)
open Lottery.AddressSampler (rank)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

def plan (m q r : Nat → Nat) :
    Moving.Plans m q (fun _ ↦ 1) (Extra.width r (width m q)) :=
  fun z _ a _ ↦
    let v := ((Extra.join r (width m q) z).symm a).2
    ⟨fun _ ↦ Ranking.frozen (unpack (m z) (q z) v), fun _ _ ↦ false⟩

def gate (m q : Nat → Nat) : Moving.Gate := fun x ↦
  let z := x.1.1.1.1
  let k := x.1.1.1.2
  let mask := Training.allowedCode (m z) (q z) k x.2
  decide (x.1.1.2.take (width m q z) = mask.1 ++ mask.2 ++ [true])

theorem gate_time (p : Inputs S W m q r) : Moving.Gate.Fast (gate m q) := by
  have c := ComputableInPolyTime.fst cardEncoding encBits
  have tr := ComputableInPolyTime.snd cardEncoding encBits
  have z := c.fst'.fst'.fst'
  have mask := Training.allowed_time (p.size.members.comp z) (p.size.queries.comp z)
    c.fst'.fst'.snd' tr
  have extra := take_time c.fst'.snd' ((width_time p).comp z)
  exact extra.decide_eq' (bitsAppend (bitsAppend mask.fst' mask.snd') (.const [true]))

def printer (p : Inputs S W m q r) : Moving.Printed (plan m q r) where
  count := .const 1
  initial x :=
    let z := x.1.1.1.1
    let w := x.1.1.2.take (width m q z)
    bitTab (m z + 1) (readBit w)
  initTime := by
    have c := ComputableInPolyTime.fst cardEncoding encUnary
    have z := c.fst'.fst'.fst'
    have w := take_time c.fst'.snd' ((width_time p).comp z)
    have a := ComputableInPolyTime.fst Moving.labelEnc encUnary
    have i := ComputableInPolyTime.snd Moving.labelEnc encUnary
    refine bitTab_time (unary_add' (p.size.members.comp z) (.const 1)) ?_
    exact readBit_time.comp ((w.comp a).prod i)
  initValue t _ := by
    dsimp only [card]
    rw [Porch.take_extra r (width m q), toss]
    apply bitTab_value
    intro i
    exact readBit_ofFn _ ((i.castAdd (q t.z+1)).castAdd 1)
  read x :=
    let z := x.1.1.1.1.1
    let w := x.1.1.1.2.take (width m q z)
    bitTab (q z + 1) fun j ↦ readBit w (m z + 1 + j)
  readTime := by
    have c := (ComputableInPolyTime.fst Moving.labelEnc encBits).fst'
    have z := c.fst'.fst'.fst'
    have w := take_time c.fst'.snd' ((width_time p).comp z)
    have a := ComputableInPolyTime.fst Moving.reportEnc encUnary
    have j := ComputableInPolyTime.snd Moving.reportEnc encUnary
    have offset := unary_add' (p.size.members.comp (z.comp a)) (.const 1)
    refine bitTab_time (unary_add' (p.size.queries.comp z) (.const 1)) ?_
    exact readBit_time.comp ((w.comp a).prod (unary_add' offset j))
  readValue t _ _ _ := by
    dsimp only [card]
    rw [Porch.take_extra r (width m q), toss]
    apply bitTab_value
    intro j
    exact readBit_ofFn _ ((Fin.natAdd (m t.z+1) j).castAdd 1)
  test _ := false
  testTime := .const false
  testValue _ _ _ _ := rfl

theorem plan_initial (m q r : Nat → Nat) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (v : Option (Mask (m z) (q z))) (j : Fin 1) :
    ((Notice.branch (plan m q r) z k a i (pack v)).policy j).initial =
      (v.getD (closed (m z) (q z))).initial := by
  simp only [Notice.branch, plan, Equiv.symm_apply_apply, unpack_pack, Ranking.frozen]

private theorem pass_iff (m q r : Nat → Nat) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (v : Option (Mask (m z) (q z))) (t : Transcript (User (m z))) :
    Moving.pass m q (Extra.width r (width m q)) (gate m q) z k
      (Extra.join r (width m q) z (a,pack v)) i t ↔ v = some (Training.allowed (q z) k t) := by
  simp only [Moving.pass, gate, Porch.take_extra r (width m q), Equiv.symm_apply_apply,
    pack_eq, Training.allowed_value, ← some_word, decide_eq_true_eq]
  exact (word_injective _ _).eq_iff

theorem covered_iff (m q r : Nat → Nat) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (v : Option (Mask (m z) (q z))) (t : Transcript (User (m z)))
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t) :
    (Notice.branch (Moving.gated (gate m q) (plan m q r)) z k a i (pack v)).covered
        (Varying.positive q z) k i t ↔
      v = some (Training.allowed (q z) k t) ∧ Cuts.Full (Varying.positive q z) k i t := by
  rw [Notice.branch, Moving.gated_iff _ _ _ _ _ _ _ run hit, pass_iff]
  refine and_congr_right fun eq ↦ ?_
  subst v
  simp only [Moving.available, plan, Equiv.symm_apply_apply, unpack_pack, Option.getD_some]
  constructor
  · rintro ⟨_,ok⟩
    exact (Training.allowed_covers run hit).mp ok
  exact fun full ↦ ⟨0, (Training.allowed_covers run hit).mpr full⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
