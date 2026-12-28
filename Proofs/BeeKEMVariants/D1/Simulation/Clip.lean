module

public import Proofs.BeeKEM.Security.PhaseCostWindow
public import Proofs.BeeKEM.Security.Indistinguishability
public import Proofs.BeeKEM.Security.Observable
public import Proofs.BeeKEM.Security.SelectCostActor
public import Proofs.BeeKEM.Wallet

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Clip

open Proofs.BeeKEM Proofs.BeeKEM.Security Live MeasureTheory
open Live.Wide.Select.Meter (Actor)

variable {U Ω S R α : Type} {k l n q : ℕ}

def Same (n k l : ℕ) : Prop := Phase.cap n k = Phase.cap n l

theorem same_cap (k : ℕ) (bound : n ≤ q) : Same n k (Phase.cap q k) := by
  unfold Same Phase.cap
  omega

theorem Same.take (h : Same n k l) {xs : List α} (size : xs.length ≤ n+1) :
    xs.take k = xs.take l := by
  rw [Phase.take_cap k size, Phase.take_cap l size, show Phase.cap n k = Phase.cap n l from h]

theorem Same.keep (h : Same n k l) {s : View} (size : s.card ≤ n+1) :
    (Retention.last k).keep s = (Retention.last l).keep s :=
  h.take (by simpa only [Finset.length_sort] using size)

theorem Same.register (h : Same n k l) {xs : List α} (size : xs.length ≤ n) (a : α) :
    (Retention.last k).registerKey xs a = (Retention.last l).registerKey xs a :=
  h.take (by simpa only [List.length_cons] using Nat.succ_le_succ size)

theorem Same.accumulate (h : Same n k l) {xs : List α} (size : xs.length ≤ n+1) :
    (Retention.last k).accumulate xs = (Retention.last l).accumulate xs := by
  rw [Retention.accumulate_eq, Retention.accumulate_eq]
  exact h.take (by simpa only [List.length_reverse] using size)

theorem Same.stream (h : Same n k l) {s all : View} (sub : s ⊆ all)
    (size : all.card ≤ n+1) (key : ℕ → α) :
    let xs := (s.sort (· ≥ ·)).reverse.map fun e ↦ (e,key e)
    (Retention.last k).accumulate xs = (Retention.last l).accumulate xs := by
  intro xs
  apply h.accumulate
  simpa only [xs,List.length_map,List.length_reverse,Finset.length_sort] using
    (Finset.card_le_card sub).trans size

theorem Same.age (h : Same n k l) {age : ℕ} (size : age ≤ n) :
    age < k ↔ age < l := by
  unfold Same Phase.cap at h
  omega

def direction (r : Request U) (b : Bool) := if r.cost = 0 then none else some b

inductive Prefix (G : Game U Ω S R) (k : ℕ) (ω : Ω) : ℕ → S → Prop where
  | start : Prefix G k ω 0 (G.init k ω).1
  | step {n : ℕ} {s : S} (seen : Prefix G k ω n s) (r : Request U) (b : Bool) :
      Prefix G k ω (n+1) (G.call k ω s r (direction r b)).state

structure Reads (G : Game U Ω S R) (q : ℕ) : Prop where
  boot : ∀ k l, 1 ≤ k → 1 ≤ l → ∀ ω, G.init k ω = G.init l ω
  call : ∀ {k l ω n s}, 1 ≤ k → 1 ≤ l → n < q → Prefix G k ω n s → Same n k l →
    ∀ r b, G.call k ω s r (direction r b) = G.call l ω s r (direction r b)

variable {G : Game U Ω S R} {A : Game.Player U R}

theorem Reads.execute (read : Reads G q) (hk : 1 ≤ k) (w : ℕ → Bool)
    {s : S} {ω : Ω} (pre : Prefix G k ω n s) (j : ℕ)
    {d : ℕ} {a : Strategy U R} (limit : a.Within d) (room : n + d ≤ q) :
    G.execute k ω w j s a = G.execute (Phase.cap q k) ω w j s a ∧
    G.finish k ω w j s a = G.finish (Phase.cap q k) ω w j s a := by
  induction a generalizing n s j d with
  | stop => exact ⟨rfl,rfl⟩
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      let ans := G.call k ω s r (direction r (w j))
      have same := read.call hk (Phase.cap_pos q hk) (by omega) pre (same_cap k (by omega)) r (w j)
      obtain ⟨trace,final⟩ := ih ans.reply (pre.step r (w j)) (j+r.cost) (limit _) (by omega)
      dsimp only [Game.execute,Game.finish]
      unfold ans at trace final
      unfold direction at same trace final
      rw [← same,trace,final]
      exact ⟨rfl,rfl⟩

theorem Reads.run (read : Reads G q) (limit : Game.QueryBound A q) (hk : 1 ≤ k)
    (w : ℕ → Bool) (ω : Ω) :
    G.run A k w ω = G.run A (Phase.cap q k) w ω ∧
    G.finalState A k w ω = G.finalState A (Phase.cap q k) w ω := by
  dsimp only [Game.run, Game.finalState]
  rw [← read.boot k _ hk (Phase.cap_pos q hk) ω]
  exact read.execute hk w .start 0 (limit _) (by simp)

theorem Reads.accept (read : Reads G q) (limit : Game.QueryBound A q) (hk : 1 ≤ k)
    (w : ℕ → Bool) (ω : Ω) (b : Bool) :
    Game.Accept k b (G.run A k w ω) ↔
      Game.Accept (Phase.cap q k) b (G.run A (Phase.cap q k) w ω) := by
  rw [← (read.run limit hk w ω).1]
  exact Phase.accept_cap k b (limit.length G k w ω)

theorem Reads.wins (read : Reads G q) (limit : Game.QueryBound A q) (hk : 1 ≤ k)
    (w : ℕ → Bool) (ω : Ω) (b : Bool) :
    Game.Wins k b (G.run A k w ω) ↔
      Game.Wins (Phase.cap q k) b (G.run A (Phase.cap q k) w ω) := by
  rw [← (read.run limit hk w ω).1]
  exact Phase.wins_cap k b (limit.length G k w ω)

variable [MeasurableSpace Ω] (μ : Measure Ω)

theorem Reads.output (read : Reads G q) (limit : Game.QueryBound A q) (hk : 1 ≤ k)
    (w : ℕ → Bool) (b : Bool) :
    G.outputProb μ A k b w = G.outputProb μ A (Phase.cap q k) b w := by
  unfold Game.outputProb
  simp only [read.accept limit hk w _ b]

noncomputable def signed (G : Game U Ω S R) (μ : Measure Ω) (A : Game.Player U R) (k : ℕ) : ℝ :=
  G.outputProb μ A k true (fun _ ↦ true) - G.outputProb μ A k true (fun _ ↦ false)

theorem Reads.signed_clip (read : Reads G q) (limit : Game.QueryBound A q) (hk : 1 ≤ k) :
    signed G μ A k = signed G μ A (min k (q+1)) :=
  congrArg₂ (· - ·) (read.output μ limit hk (fun _ ↦ true) true)
    (read.output μ limit hk (fun _ ↦ false) true)

theorem Reads.actor_clip {σ : Type} (read : Reads G (q+1)) (a : Actor U R σ) (hk : 1 ≤ k) :
    signed G μ (a.player (q+1)) k = signed G μ (a.player (q+1)) (min k (q+2)) :=
  read.signed_clip μ (a.queryBound _) hk

theorem signed_bound [IsProbabilityMeasure μ] (G : Game U Ω S R) (A : Game.Player U R) (k : ℕ) :
    |signed G μ A k| ≤ 1 :=
  Game.ki_le_one

end BeeKEMVariants.Dynamic.D1Clip
