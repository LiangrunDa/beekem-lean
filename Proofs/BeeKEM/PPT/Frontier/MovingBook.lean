module

public import Proofs.BeeKEM.PPT.Frontier.MovingPrint
public import Proofs.BeeKEM.PPT.Frontier.MovingPick

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers (Seat Card card cardEncoding)

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {G : Plans m q L r}

def available (G : Plans m q L r) : Records.Criteria m q r :=
  fun z k a i t ↦ ∃ j, Levels.Online.Covers (((G z k a i).policy j).atLog t)
    (Varying.positive q z) k i t

namespace Auto

variable {M Q h n : Nat}

def meets (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M))
    (Y : Listing M Q n) (j : Fin n) : Bool :=
  let F := (Y.policy j).atLog t
  Scan.outsideWallet F t.log k && decide ((Levels.Online.pick F hh t).profile.keep i = h)

private theorem meets_iff (hh : 0 < h) (k : Nat) (i : Wide.Slot Q) (t : Transcript (User M))
    (Y : Listing M Q n) (j : Fin n) (run : Levels.Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) :
    meets hh k i t Y j = true ↔ Levels.Online.Covers ((Y.policy j).atLog t) hh k i t := by
  rw [Levels.Online.covers_iff run hit.2.2]
  simp only [meets, Bool.and_eq_true, Scan.outsideWallet_iff, decide_eq_true_eq]

def firstIndex (test : Fin n → Bool) : Nat :=
  (((List.ofFn id).find? test).map Fin.val).getD n

private theorem selected (test : Fin n → Bool) (ok : ∃ j, test j = true) :
    ∃ j, firstIndex test = j.val ∧ test j = true := by
  obtain ⟨a, hit⟩ := ok
  unfold firstIndex
  cases eq : (List.ofFn id).find? test with
  | some j => exact ⟨j, rfl, List.find?_some eq⟩
  | none => exact (List.find?_eq_none.mp eq a (List.mem_ofFn.mpr ⟨a, rfl⟩) hit).elim

private theorem firstIndex_value {f : Nat → Bool} {test : Fin n → Bool}
    (eq : ∀ i : Fin n, f i.val = test i) :
    Records.choose n f n = firstIndex test := by
  have ids : List.range n = (List.ofFn (id : Fin n → Fin n)).map Fin.val := by
    refine List.ext_getElem (by simp) fun _ _ _ ↦ ?_
    simp
  rw [Records.choose, ids, List.find?_map, show f ∘ Fin.val = test from funext eq, firstIndex]

end Auto

open Auto

def auto (G : Plans m q L r) : Plans m q L r :=
  fun z k a i ↦ {
    policy := (G z k a i).policy
    test j t := Screen.judge k i.val t &&
      decide (firstIndex (meets (Varying.positive q z) k i t (G z k a i)) = j.val)
  }

theorem auto_sound (G : Plans m q L r) : Sound (auto G) := by
  intro z k _ _ a i
  constructor
  · intro j t hit
    exact (Screen.judge_iff k i.val t).mp (Bool.and_eq_true_iff.mp hit).1
  intro t j l x y
  simp only [auto, Bool.and_eq_true, decide_eq_true_eq] at x y
  exact Fin.ext (x.2.symm.trans y.2)

theorem auto_iff (G : Plans m q L r) (z k : Nat) (a : Fin (Phase.Private.count r z))
    (i : Wide.Slot (q z)) (t : Transcript (User (m z)))
    (run : Levels.Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k i.val t) :
    available G z k a i t ↔ (auto G z k a i).covered (Varying.positive q z) k i t := by
  have eq := fun j ↦ meets_iff (Varying.positive q z) k i t (G z k a i) j run hit
  constructor
  · rintro ⟨j, ok⟩
    obtain ⟨l, chosen, yes⟩ := selected _ ⟨j, (eq j).mpr ok⟩
    refine ⟨l, ?_, (eq l).mp yes⟩
    simp only [auto, Bool.and_eq_true, Screen.judge_iff, decide_eq_true_eq]
    exact ⟨hit, chosen⟩
  rintro ⟨j, _, ok⟩
  exact ⟨j, ok⟩

namespace Auto

def evaluate (u : Printed G) (x : Card × Word) (j : Nat) : Bool :=
  let z := x.1.1.1.1
  let w := (u.initial (x.1,j), u.read ((x.1,j),x.2))
  let h := Varying.height q z
  Inspect.walletOK (q z) x.1.1.1.2 (left (right x.2)) w &&
    decide (layerKeep (pick (m z) (q z) h w x.2) x.1.2 = h)

private theorem evaluate_time (p : Inputs S W m q r) (u : Printed G) :
    ComputableInPolyTime (fun x : (Card × Word) × Nat ↦ evaluate u x.1 x.2)
      (encProd (encProd cardEncoding encBits) encUnary) encBool := by
  have a := ComputableInPolyTime.fst (encProd cardEncoding encBits) encUnary
  have j := ComputableInPolyTime.snd (encProd cardEncoding encBits) encUnary
  have z := a.fst'.fst'.fst'.fst'
  have qz := p.size.queries.comp z
  have h := p.size.height.comp z
  have lab := a.fst'.prod j
  have w := (u.initTime.comp lab).prod (u.readTime.comp (lab.prod a.snd'))
  have free := Inspect.walletOK_time qz a.fst'.fst'.fst'.snd' (left_time (right_time a.snd')) w
  have tab := pick_time (p.size.members.comp z) qz h w a.snd'
  exact bool_and' free ((layerKeep_time tab a.fst'.snd').decide_eq' h)

private theorem evaluate_value (u : Printed G) (t : Seat m q r) (v : Transcript (User (m t.z)))
    (hb : DagBound (q t.z) v.dag) (j : Fin (L t.z)) :
    evaluate u (card t,reportCode (q t.z) v) j.val =
      meets (Varying.positive q t.z) t.k t.i v (G t.z t.k t.a t.i) j := by
  let F := (policy G t j).atLog v
  dsimp only [evaluate]
  rw [u.initValue t j, u.readValue t j v hb]
  change (Inspect.walletOK (q t.z) t.k (left (right (reportCode (q t.z) v))) (maskBits F) &&
    decide (layerKeep (pick (m t.z) (q t.z) (Varying.height q t.z) (maskBits F)
      (reportCode (q t.z) v)) t.i.val = Varying.height q t.z)) = _
  rw [pick_value (Varying.positive q t.z) F v hb (Nat.lt_succ_self _), layerKeep_value]
  have free : Inspect.walletOK (q t.z) t.k (left (right (reportCode (q t.z) v))) (maskBits F) =
      Scan.outsideWallet F v.log t.k := by
    rw [reportCode, right_pair, left_pair, Bool.eq_iff_iff, Inspect.walletOK_iff,
      Scan.outsideWallet_iff]
  rw [free]
  rfl

def index (u : Printed G) (x : Card × Word) : Nat :=
  Records.choose (L x.1.1.1.1) (evaluate u x) (L x.1.1.1.1)

private theorem index_time (p : Inputs S W m q r) (u : Printed G) :
    ComputableInPolyTime (index u) (encProd cardEncoding encBits) encUnary := by
  have seat := ComputableInPolyTime.fst cardEncoding encBits
  have n := u.count.comp seat.fst'.fst'.fst'
  exact Records.choose_time n (evaluate_time p u) n

private theorem index_value (u : Printed G) (t : Seat m q r) (v : Transcript (User (m t.z)))
    (hb : DagBound (q t.z) v.dag) :
    index u (card t,reportCode (q t.z) v) =
      firstIndex (meets (Varying.positive q t.z) t.k t.i v (G t.z t.k t.a t.i)) :=
  firstIndex_value (evaluate_value u t v hb)

def grade (u : Printed G) (x : Label × Word) : Bool :=
  let k := x.1.1.1.1.2
  let log := left (right x.2)
  let guess := readBit (right (right x.2)) 0
  let ok := Inspect.predicate (left x.2) log k && guess
  (ok && Inspect.targeted log x.1.1.2) && decide (index u (x.1.1,x.2) = x.1.2)

theorem grade_time (p : Inputs S W m q r) (u : Printed G) :
    ComputableInPolyTime (grade u) reportEnc encBool := by
  have seat := ComputableInPolyTime.fst labelEnc encBits
  have tr := ComputableInPolyTime.snd labelEnc encBits
  have log := left_time (right_time tr)
  have guess := readBit_time.comp ((right_time (right_time tr)).prod (.const 0))
  have ok := Inspect.predicate_time (left_time tr) log seat.fst'.fst'.fst'.snd'
  have mark := Inspect.targeted_time log seat.fst'.snd'
  have row := (index_time p u).comp (seat.fst'.prod tr)
  exact bool_and' (bool_and' (bool_and' ok guess) mark) (row.decide_eq' seat.snd')

theorem grade_value (u : Printed G) (t : Seat m q r) (j : Fin (L t.z))
    (x : Transcript (User (m t.z))) (h : DagBound (q t.z) x.dag) :
    grade u ((card t,j.val),reportCode (q t.z) x) = (auto G t.z t.k t.a t.i).test j x := by
  simp only [grade, index_value u t x h]
  rw [Bool.eq_iff_iff]
  simp only [auto, Screen.judge_iff, card, reportCode, left_pair, right_pair, Bool.and_eq_true,
    Inspect.predicate_iff h, Inspect.targeted_iff, Screen.Accept, Game.Accept, Screen.Marked,
    Common.Targets, Common.all, true_and]
  rfl

end Auto

def auto_print (p : Inputs S W m q r) (u : Printed G) : Printed (auto G) where
  count := u.count
  initial := u.initial
  initTime := u.initTime
  initValue := u.initValue
  read := u.read
  readTime := u.readTime
  readValue := u.readValue
  test := Auto.grade u
  testTime := Auto.grade_time p u
  testValue := Auto.grade_value u

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Moving
