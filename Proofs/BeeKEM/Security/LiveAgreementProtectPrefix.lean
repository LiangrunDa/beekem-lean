module

public import Proofs.BeeKEM.Security.LiveAgreementProtect

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe

open Cost (Tick)
open IdealSecret SingleChallenge Wide.Select.Common.Pack

variable {U Ω R : Type} {P : Suite} {n k j q : Nat}

variable [DecidableEq U]

open List
open Phase.Traffic.Bands (truncate run_take)

omit [DecidableEq U] in
theorem guard_truncate {X : Type} (F : Live.Monitor.Policy U R X) (b : Bool) (s : X)
    (a : Strategy U R) (l : Nat) :
    F.guard b s (truncate a l) = truncate (F.guard b s a) l := by
  induction l generalizing a s with
  | zero => simp only [truncate,Live.Monitor.Policy.guard]
  | succ l ih =>
    cases a with
    | stop => rfl
    | ask r next =>
      by_cases h : (F.allow s r).value = true
      · simp only [truncate,Live.Monitor.Policy.guard,h,↓reduceIte,ih]
      simp only [truncate,Live.Monitor.Policy.guard,h,Bool.false_eq_true,↓reduceIte]

omit [DecidableEq U] in
theorem applied_prefix {S X : Type} (F : Live.Monitor.Policy U R X)
    (G : Game U Ω S R) (k : Nat) (x : Ω) (w : Nat → Bool)
    (A : Game.Player U R) (b : Bool) :
    (G.run (F.apply b A) k w x).log <+: (G.run A k w x).log := by
  have h : Monitor.Outcome (G.run A k w x) (fun b ↦ G.run (F.apply b A) k w x) :=
    F.outcome G k x w 0 _ _ _
  rcases h with done | ⟨pr,_,_,e⟩
  · dsimp only at done
    rw [done]
  cases b with
  | true => exact pr
  | false => dsimp only at e; rw [e]; exact pr

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Game.Player U (Response U P n))
    (check : Probe U) (b : Bool)

theorem stable_between {small front : List (Query U)}
    (pre : small <+: front) (sub : front <+: ((D.derived f).game.run A k w ω).log) :
    StableLog (replay small) (replay front) small front := by
  let B := fun y ↦ truncate (A y) front.length
  have eq : ((D.derived f).game.run B k w ω).log = front :=
    (run_take (D.derived f).game A k ω w front.length).trans (prefix_iff_eq_take.mp sub).symm
  rw [← eq] at pre ⊢
  rw [← replay_derived D k ω w B f]
  exact stable_log_derived D k ω w B f pre

theorem protect_kept (front : List (Query U)) :
    front <+: ((D.derived f).game.run ((protect check).apply b A) k w ω).log ↔
      front <+: ((D.derived f).game.run A k w ω).log ∧
        ∀ s, s <+: front → s ≠ [] → (check (replay s) s).value = true := by
  constructor
  · intro h
    exact ⟨h.trans (applied_prefix _ _ _ _ _ _ _),
      fun s sub ↦ protect_prefix D f k ω w A check b s (sub.trans h)⟩
  rintro ⟨sub,valid⟩
  let B := fun y ↦ truncate (A y) front.length
  have eq : ((D.derived f).game.run B k w ω).log = front :=
    (run_take (D.derived f).game A k ω w front.length).trans (prefix_iff_eq_take.mp sub).symm
  have same := (protect_iff D f k ω w B check b).mpr (by rw [eq]; exact valid)
  have split : (protect check).apply b B =
      fun y ↦ truncate (((protect check).apply b A) y) front.length :=
    funext fun y ↦ guard_truncate _ _ _ (A y) _
  have logs := congrArg Transcript.log same
  rw [split,run_take,eq] at logs
  exact prefix_iff_eq_take.mpr logs.symm

theorem protect_stop (r : Query U)
    (more : (((D.derived f).game.run ((protect check).apply b A) k w ω).log ++ [r]) <+:
      ((D.derived f).game.run A k w ω).log) :
    let cut := ((D.derived f).game.run ((protect check).apply b A) k w ω).log ++ [r]
    (check (replay cut) cut).value = false := by
  let z := ((D.derived f).game.run ((protect check).apply b A) k w ω).log
  intro cut
  apply Bool.eq_false_iff.mpr
  intro ok
  have absurd : cut <+: z := by
    apply (protect_kept D f k ω w A check b cut).mpr
    refine ⟨more,?_⟩
    intro s sub ne
    by_cases short : s.length ≤ z.length
    · exact protect_prefix D f k ω w A check b s
        (prefix_of_prefix_length_le sub (prefix_append z [r]) short) ne
    have len : cut.length = z.length + 1 := List.length_append
    rw [sub.eq_of_length_le (by omega)]
    exact ok
  have len := absurd.length_le
  change (z ++ [r]).length ≤ z.length at len
  simp at len

theorem protect_early_iff :
    let t := (D.derived f).game.run A k w ω
    let z := (D.derived f).game.run ((protect check).apply b A) k w ω
    Live.Monitor.Early k t z ↔ ∃ front r, (front ++ [r]) <+: t.log ∧
      BeePred (replay front) k front ∧
      (check (replay (front ++ [r])) (front ++ [r])).value = false := by
  intro t z
  have zk : z.log <+: t.log := applied_prefix _ _ _ _ _ _ _
  have zg : z.dag = replay z.log := replay_derived D k ω w _ f
  constructor
  · rintro ⟨short,safe⟩
    obtain ⟨rest,part⟩ := zk
    cases rest with
    | nil =>
      rw [List.append_nil] at part
      rw [part] at short
      exact (Nat.lt_irrefl _ short).elim
    | cons r rs =>
      have sub : (z.log ++ [r]) <+: t.log := by
        refine ⟨rs,?_⟩
        rwa [List.append_assoc,List.singleton_append]
      rw [zg] at safe
      exact ⟨z.log,r,sub,safe,protect_stop D f k ω w A check b r sub⟩
  rintro ⟨front,r,sub,safe,bad⟩
  have not_kept : ¬ (front ++ [r]) <+: z.log := by
    intro kept
    have good := protect_prefix D f k ω w A check b _ kept (by simp)
    rw [bad] at good
    contradiction
  have lt : z.log.length < (front ++ [r]).length :=
    Nat.lt_of_not_ge fun le ↦ not_kept (prefix_of_prefix_length_le sub zk le)
  have le : z.log.length ≤ front.length := by
    simpa only [List.length_append,List.length_singleton,Nat.lt_succ_iff] using lt
  have pre : front <+: t.log := (prefix_append _ [r]).trans sub
  have pr := prefix_of_prefix_length_le zk pre le
  refine ⟨lt.trans_le sub.length_le,?_⟩
  rw [zg]
  exact (stable_between D f k ω w A pr pre).safe safe

end Observe

end Proofs.BeeKEM.Security.Live.Agreement
