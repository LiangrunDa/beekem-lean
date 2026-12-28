module

public import Proofs.BeeKEM.PPT.Frontier.RankGate

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Online
open Live.Wide.Select.Levels.Online.Adaptive (Policy Listing Jobs)
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc address decode decode_value splitRow rows
  rowCount direction width FlexSheet FlexSheets RawSheet RawSheets)
open Select.Meter.Actor (Tagged select)
open Phase.Private (fix)

namespace Moving

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q L r}

abbrev Gate := Card × Word → Bool
def Gate.Fast (g : Gate) := ComputableInPolyTime g (encProd cardEncoding encBits) encBool

def pass (m q r : Nat → Nat) (g : Gate) : Records.Criteria m q r :=
  fun z k a i x ↦ g ((((z,k),toss a),i.val),reportCode (q z) x) = true

def gated (g : Gate) (G : Plans m q L r) : Plans m q L r :=
  fun z k a i ↦ {
    policy := (G z k a i).policy
    test j x := g ((((z,k),toss a),i.val),reportCode (q z) x) && (auto G z k a i).test j x
  }

theorem gated_sound (g : Gate) (G : Plans m q L r) : Sound (gated g G) := by
  intro z k pos cap a i
  obtain ⟨ok,uniq⟩ := auto_sound G z k pos cap a i
  exact ⟨fun j t ready ↦ ok j t (Bool.and_eq_true_iff.mp ready).2,
    fun t j l one two ↦ uniq t j l (Bool.and_eq_true_iff.mp one).2 (Bool.and_eq_true_iff.mp two).2⟩

theorem gated_iff (g : Gate) (G : Plans m q L r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)) (x : Transcript (User (m z)))
    (run : Levels.Replay.RealLog (q z) (Varying.positive q z) k x)
    (hit : Screen.Accept k i.val x) :
    (gated g G z k a i).covered (Varying.positive q z) k i x ↔
      pass m q r g z k a i x ∧ available G z k a i x := by
  rw [auto_iff G z k a i x run hit]
  constructor
  · rintro ⟨j,yes,safe⟩
    exact ⟨(Bool.and_eq_true_iff.mp yes).1,j,(Bool.and_eq_true_iff.mp yes).2,safe⟩
  rintro ⟨good,j,yes,safe⟩
  exact ⟨j,Bool.and_eq_true_iff.mpr ⟨good,yes⟩,safe⟩

def gated_print (p : Inputs S W m q r) {g : Gate} (fast : Gate.Fast g) (u : Printed G) :
    Printed (gated g G) where
  count := u.count
  initial := u.initial
  initTime := u.initTime
  initValue := u.initValue
  read := u.read
  readTime := u.readTime
  readValue := u.readValue
  test v := g (v.1.1,v.2) && Auto.grade u v
  testTime := by
    have lab := ComputableInPolyTime.fst labelEnc encBits
    have rpt := ComputableInPolyTime.snd labelEnc encBits
    exact bool_and' (fast.comp (lab.fst'.prod rpt)) (Auto.grade_time p u)
  testValue t j x dg := by
    rw [Auto.grade_value u t j x dg]
    rfl

end Moving

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
