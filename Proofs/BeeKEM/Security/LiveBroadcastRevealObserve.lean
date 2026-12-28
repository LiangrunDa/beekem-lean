module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealBridge
public import Proofs.BeeKEM.Security.CommonIntervalClipOffer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

open Common.Route.Adaptive.Prefix
open Common.Route (Initial)
open Proofs.BeeKEM.Security.Batch (Pair)

structure Trace (P : Suite) (n m : Nat) where
  registry : Initial P m
  previous : Inbox P n
  pending : List (Pair P)
  win : Window m
  done : Bool

instance [Countable P.PK] [Countable P.SK] : Countable (Trace P n m) :=
  Function.Injective.countable (f := fun z : Trace P n m ↦
    (z.registry,z.previous,z.pending,z.win,z.done)) (by
    rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩ eq
    simpa only [Prod.mk.injEq, Trace.mk.injEq] using eq)

namespace Plan

variable (B : Plan P n a)

def start (a : User m) (pk : Initial P m) : Trace P n m :=
  ⟨pk, [], [], ⟨a,0,0⟩, false⟩

def memo (pk : Initial P m) (d : Nat) (ls : Inbox P n) : Trace P n m :=
  ⟨pk,ls,[],(B.endAt pk d ls).window, decide (d = B.limit) || !(B.more pk ls)⟩

def observe : Auto.Observer P (n+1) m (Trace P n m) where
  start := start a
  stop z _ := z.done
  step z r y := match r with
    | .compromise .. => {z with pending := Warm.inspect y}
    | .reveal .. => B.memo z.registry z.previous.length ((z.pending,inspect y)::z.previous)
    | _ => z

end Plan

variable (D : Data (User m) (Draw P m q h) P (n+1)) (f : Transform (Draw P m q h) (n+1))
    (x : Draw P m q h) (t : Nat → Bits (n+1)) (w : Nat → Bool) (k : Nat)

local notation "I" => D.publicInputs x
local notation "act" => Common.Route.Adaptive.Prefix.actual D f x t w k
local notation "go" => follow D f x t w k

variable (B : Plan P n a)
local notation "seen" => Auto.scan (Span.others a) (B.observe)
local notation "readAt" => signal D f x k
local notation "reg" => D.initial x

theorem frozen (z : Trace P n m) (done : z.done = true) (hist : Auto.History P (n+1) m) :
    seen z hist = (z,0) := by
  cases hist <;> simp [Auto.scan, Plan.observe, done]

theorem scan_round (d : Nat) (hs : Replies P m n)
    (next : Signal P n → Tail P m n) (z : Trace P n m)
    (wait : z.done = false) (round : z.previous.length = d) (room : d+1 ≤ q+1) :
    ∃ ys, let i := readAt a d
          let u := B.memo z.registry d (i::z.previous)
          let more := seen u (go 0 (stage I a (d+1)) (next i ys)).1
          seen z (go 0 (stage I a d) (Plan.ask (a := a) d next hs)).1 =
            (more.1,max (d+1) more.2) := by
  have answer1 := snap D f x t w k a d 0
  have prices := cost D x a d room
  simp only [Plan.ask, follow, Request.cost, Nat.add_zero, move, answer1.1, answer]
  simp only [Auto.scan, Auto.barrier, Plan.observe, wait, Span.others, ne_eq,
    not_true_eq_false, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    prices.1, prices.2.1, prices.2.2, answer1.2, inspect, round, ← max_assoc, max_self]
  exact ⟨_,rfl⟩

def previous (feed : Nat → Signal P n) (j : Nat) := (List.range j).reverse.map feed

theorem next (feed : Nat → Signal P n) (j : Nat) :
    previous feed (j+1) = feed j :: previous feed j := by
  simp [previous, List.range_succ]

variable (ok : B.Fits q)
include ok

theorem scan_after (r d : Nat) (ls : Inbox P n) (hs : Replies P m n)
    (len : ls = previous (readAt a) (d+1)) (left : d+r = B.limit) :
    let z := B.resolve reg (readAt a) r d ls
    let info := seen (B.memo reg d ls) (go 0 (stage I a (d+1)) (B.after reg r d ls hs)).1
    info.1.win = z.window ∧ info.1.previous = previous (readAt a) (z.early+1) ∧
      max (d+1) info.2 = z.early+1 := by
  induction r generalizing d ls hs with
  | zero =>
    have done : (B.memo reg d ls).done = true := by
      simp [Plan.memo, show d = B.limit from left]
    dsimp only
    rw [frozen B _ done]
    exact ⟨rfl,len,max_eq_left (Nat.zero_le _)⟩
  | succ r ih =>
    rw [Plan.resolve, Plan.after]
    split
    · rename_i keep
      have length : ls.length = d+1 := by simp [len,previous]
      have waiting : (B.memo reg d ls).done = false := by
        simp [Plan.memo, keep, show d ≠ B.limit by omega]
      have bound := B.before reg ok (d+1) (([],none)::ls) (congrArg Nat.succ length) (by omega)
      let loop := fun i ↦ B.after reg r (d+1) (i::ls)
      obtain ⟨ys,step⟩ := scan_round D f x t w k B (d+1) hs loop (B.memo reg d ls)
        waiting length (by omega)
      have matched : readAt a (d+1) :: ls = previous (readAt a) (d+2) := by rw [next, len]
      have rest := ih (d+1) _ ys matched (by omega)
      dsimp only at step ⊢
      rw [step]
      exact ⟨rest.1,rest.2.1,(max_assoc _ _ _).symm.trans
        ((congrArg (fun c ↦ max c _) (max_eq_right (Nat.le_succ _))).trans rest.2.2)⟩
    · rename_i stop
      have done : (B.memo reg d ls).done = true := by simp [Plan.memo, stop]
      dsimp only
      rw [frozen B _ done]
      exact ⟨rfl,len,max_eq_left (Nat.zero_le _)⟩

theorem position :
    let z := chosen D f x k B
    let info := Auto.position (Span.others a) B.observe D f x t w k B.player
    info.1.win = z.window ∧ info.1.previous = previous (readAt a) (z.early+1) ∧
      info.2 = z.early+1 := by
  let loop := fun i ↦ B.after reg B.limit 0 [i]
  let start : Trace P n m := Plan.start a reg
  let ys : Replies P m n := [.inl (.ready reg),.inl (.created a (reg a))]
  obtain ⟨hs,step⟩ := scan_round D f x t w k B 0 ys loop start rfl rfl (Nat.succ_pos _)
  have eq : Auto.position (Span.others a) B.observe D f x t w k B.player =
      seen start (go 0 (stage I a 0) (Plan.ask (a := a) 0 loop ys)).1 := by
    simp only [Auto.position, Auto.run, Plan.player, follow, Auto.scan, Plan.observe,
      Auto.barrier, Plan.start, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      Common.Route.Adaptive.Prefix.required, Nat.zero_max]
    rfl
  have rest := scan_after D f x t w k B ok B.limit 0 [readAt a 0] hs rfl (Nat.zero_add _)
  dsimp only at step ⊢
  rw [eq,step]
  exact rest

theorem summary :
    let z := chosen D f x k B
    let info := Auto.summary (Span.others a) B.observe D f x k B.player
    info.1.win = z.window ∧ info.1.previous = previous (readAt a) (z.early+1) ∧
      info.2 = z.early+1 :=
  position D f x _ _ k B ok

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
