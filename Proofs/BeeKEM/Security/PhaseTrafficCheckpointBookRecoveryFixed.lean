module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryQuick

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

namespace Fixed

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {F : Feature m q 2} {early : User m → Bool}

open Private.Window
open Agreement.Observe.Windows (latest latest_top latest_pre)

variable {lo hi : Wide.Slot q}

structure Anchor (hi : Wide.Slot q) (qs : List (Query (User m))) : Prop where
  bound : ∀ i : Wide.Slot q, Targets (Common.all m) qs i → i ≤ hi
  hold : ∃ pre, pre <+: qs ∧ Targets (Common.all m) pre hi ∧
    BeePred (Agreement.replay pre) 0 pre

theorem longer {g : DAG} (ok : BeePred g 0 qs) (a : Nat) : BeePred g a qs := by
  intro u c e hit x l leak n newest
  rcases ok u c e hit x l leak n newest with ⟨pos,_⟩ | pcs | ⟨pos,_⟩
  · exact (Nat.lt_irrefl _ pos).elim
  · exact .inr (.inl pcs)
  exact (Nat.lt_irrefl _ pos).elim

theorem lift {pre post : List (Query (User m))} (sub : pre <+: post)
    (hit : Targets (Common.all m) pre i) : Targets (Common.all m) post i := by
  obtain ⟨⟨u,c,on,h⟩,x,rot⟩ := hit
  exact ⟨⟨u,c,on,sub.subset h⟩,x,sub.subset rot⟩

theorem Anchor.latest (ok : Anchor hi qs) (a : Nat) :
    Common.Interval.Latest (Common.all m) (latest a qs) hi := by
  obtain ⟨pre,sub,hit,safe⟩ := ok.hold
  exact ⟨lift (latest_top sub (longer safe a)) hit,
    fun j target ↦ ok.bound j (lift (latest_pre a qs) target)⟩

theorem last {P : Suite} {Ω : Type} {n : Nat}
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Wide.Player P n m) (a : Nat)
    (ok : AtCut lo early (Public.visible ((D.derived f).game.run A k w ω)))
    (keep : Anchor hi ((D.derived f).game.run A k w ω).log) :
    Between F a (rows lo early) hi.succ
      (Last.front a (Public.visible ((D.derived f).game.run A k w ω))) := by
  let t := Public.visible ((D.derived f).game.run A k w ω)
  let B := Agreement.Observe.Windows.Only.player a A
  let v := Public.visible ((D.derived f).game.run B k w ω)
  have eq : v = Last.front a t := Last.front_eq D f k ω w A a
  have sub : v.log <+: t.log := by rw [eq]; exact latest_pre a t.log
  have good : BeePred v.dag a v.log := eq.symm ▸ Last.front_safe a t
  have vr := Learning.Replayed.derived D f B k w ω.1 ω.2
  have tr := Learning.Replayed.derived D f A k w ω.1 ω.2
  have log := Truth.derived D f A k w ω
  have initial := (ok.schedule tr log).shorten vr tr log.log.toActual
    (Opening.chronology D f A k w ω) sub
  have anchor : Common.Interval.Latest (Common.all m) v.log hi := by
    rw [eq]
    exact keep.latest a
  rw [← eq]
  exact Recovery.convert (initial.latest vr (Truth.derived D f B k w ω).log good anchor)

def read (s : Pack.Syntax.State (User m)) (z : Query (User m)) : Pack.Syntax.State (User m) :=
  let cmd := Learning.Journal.command z
  match s with
  | none => if 0 < Pack.issued z then (Quick.step (Learning.Journal.boot z) cmd).state else none
  | some g => (Quick.step (some g) cmd).state

def decode (xs : List (Query (User m))) : DAG :=
  Pack.Syntax.dag ((Learning.Journal.key xs).foldl read none)

theorem decode_eq (xs : List (Query (User m))) : decode xs = Agreement.replay xs := by
  have same : read (m := m) = Learning.Journal.read := by
    funext s z
    cases s <;> simp only [read,Learning.Journal.read,Quick.step_eq]
  rw [decode,same]
  rfl

def test (hi : Wide.Slot q) (d : Nat) (qs : List (Query (User m))) : Bool :=
  let pre := qs.take d
  decide (∀ i, Common.target (Common.all m) qs i = true → i ≤ hi) &&
    Common.target (Common.all m) pre hi && (Cost.check (decode pre) 0 pre).value

theorem tested {d : Nat} (ok : test hi d qs = true) : Anchor hi qs := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Common.target_iff,Cost.check_iff,decode_eq] at ok
  exact ⟨ok.1.1,qs.take d,List.take_prefix ..,ok.1.2,ok.2⟩

end Fixed

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
