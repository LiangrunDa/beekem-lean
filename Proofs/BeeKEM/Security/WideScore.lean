module

public import Proofs.BeeKEM.Security.WideHonest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev Player (P : Suite) (n m : Nat) :=
  Game.Player (User m) (Controller.Reply n (Reply (User m) P))

def Supported (hh : 0 < h) (x : Draw P m q h) (p : Public.Root (User m) P) : Prop :=
  p.tree.Perfect ∧ p.tree.depth = h ∧ p.op ≤ q+1 ∧ ∀ l < h,
    ∀ a ∈ layerPeers p.tree p.author (tape hh x (Repeated.slot q p.op)) l,
      a ∈ List.ofFn (prior (Repeated.slot q p.op) (table x))

def judge (k : Nat) : Option (Transcript (User m)) → Bool
  | none => false
  | some tr => verdict k tr

theorem judge_iff (k : Nat) (a : Option (Transcript (User m))) :
    judge k a = true ↔ ∃ tr, a = some tr ∧ Game.Accept k true tr := by
  cases a <;> simp [judge, verdict, Game.Accept, Cost.check_iff]

def score (k : Nat) (A : Player P n m) (I : Public.Inputs (User m) P)
    (i : Slot q) (t : Position.Prefix (Bits n) (q+1)) (pad z : Bits n)
    (roots : Slot q → Bits n) : Bool :=
  judge k (I.select k i.val (Position.extend t pad) pad z
    (fun p _ ↦ if Repeated.slot q p.op = i then pad else roots (Repeated.slot q p.op)) A)

def values (e : P.SK ↪ Bits n) (x : Draw P m q h) (s : Slot q) := e (root x s).2

def accept (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Player P n m)
    (i : Slot q) (start : Nat) (b : Bool) (w : Side P n m q h) : Bool :=
  let x := w.1.1
  score k A (stage hh fill x start) i w.1.2 (e fill)
    (if b then values e x i else w.2) (values e x)

variable {K : Keys P} {x : Draw P m q h} (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK)
    (k : Nat) (A : Player P n m) (i : Slot q) (t : Position.Prefix (Bits n) (q+1))

theorem honest_value (v : Valid K x) (p : Public.Root (User m) P) (ok : Supported hh x p) :
    (generate m q h hh K e).rootOutput x p = values e x (Repeated.slot q p.op) := by
  simp only [Data.rootOutput, generate, ok.2.1, tape, lt_self_iff_false, ↓reduceDIte, values, v.2]

theorem honest_patch (v : Valid K x) (p : Public.Root (User m) P) (ok : Supported hh x p) :
    ((generate m q h hh K e).publicInputs x).patch p.author p.op p.tree =
      (stage hh fill x 0).patch p.author p.op p.tree :=
  (packet_honest hh fill (Repeated.slot q p.op) p.author p.tree v ok.1 ok.2.1 ok.2.2.2).symm

theorem honest_score (v : Valid K x)
    (many : ((generate m q h hh K e).publicInputs x).Multi k A (Supported hh x))
    (z : Bits n) :
    score k A (stage hh fill x 0) i t (e fill) z (values e x) = true ↔
    Public.accept k z (((generate m q h hh K e).controller.tree A k x).continuation
      i.val (Position.extend t (e fill))) := by
  rw [score, judge_iff]
  let D := generate m q h hh K e
  let other := fun p : Public.Root (User m) P ↦
    if Repeated.slot q p.op = i then e fill else values e x (Repeated.slot q p.op)
  refine D.replay_accept x k A i.val _ (e fill) z (stage hh fill x 0) other rfl ?_
  refine many.along (J := stage hh fill x 0) rfl (honest_patch hh e fill v) _ _ _ ?_
  intro p ok away
  have ne : Repeated.slot q p.op ≠ i :=
    fun eq ↦ away ((Repeated.slot_val ok.2.2.1).symm.trans (congrArg Fin.val eq))
  exact (honest_value hh e v p ok).trans (ite_eq_right ne).symm

theorem accept_iff (v : Valid K x)
    (many : ((generate m q h hh K e).publicInputs x).Multi k A (Supported hh x))
    (outside : Bits n) (b : Bool) :
    accept hh e fill k A i 0 b ((x, t), outside) = true ↔
      ((x, t), outside) ∈ Position.single ((generate m q h hh K e).controller.tree A k)
        (Game.Accept k true) (q+1) i.val b := by
  let D := generate m q h hh K e
  let d := D.controller.tree A k x
  let a := Position.extend t (e fill)
  have same : d.probe i.val (Position.extend t outside) = d.probe i.val a :=
    ReadTree.probe_prefix _ fun j hj ↦ by
      simp [a, Position.extend, hj.trans i.isLt]
  change score _ _ _ _ _ _ (if b then values e x i else outside) _ = true ↔
    Position.observe (Game.Accept k true) b outside (d.probe i.val (Position.extend t outside))
  rw [honest_score hh e fill k A i t v many, same]
  change Public.accept k _ (d.continuation i.val a) ↔ _
  cases eq : d.probe i.val a with
  | none => simp [Public.accept, ReadTree.continuation, eq, Position.observe]
  | some f =>
    have val : d.value i.val a = some f.1 := by rw [ReadTree.value, eq]; rfl
    obtain ⟨p, loc, op, _, real⟩ := D.value_hit x k A i.val a val
    have support := (Data.multi_hit (D := D) many loc).2
    have idx : Repeated.slot q p.op = i :=
      Fin.ext (by rw [Repeated.slot_val (by omega : p.op ≤ q+1), op, Nat.add_sub_cancel])
    have hit : values e x i = f.1 := by
      rw [← idx, ← honest_value hh e v p support, real]
    simp [Public.accept, ReadTree.continuation, eq, Position.observe, hit]

end Proofs.BeeKEM.Security.Live.Wide
