module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesSafe
public import Proofs.BeeKEM.Security.LiveGrowingResponses
public import Proofs.BeeKEM.Security.LiveGrowingScope
public import Proofs.BeeKEM.Security.PhaseOpeningTime

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open IdealSecret

def player (a b : User m) (xs : List (User m)) (r : Nat) (work : List (User m))
    (judge : Round.Judge (User m) P n) := play (requests a b xs r work) judge

def cost (l r f : Nat) := 9 + 3*l + l*(l+1)/2 + f*(r+3)

theorem length (a b : User m) (xs : List (User m)) (r : Nat) (work : List (User m)) :
    (requests a b xs r work).length = cost xs.length r work.length := by
  have tail (C : User m → Nat) : (tasks r C work).length = work.length * (r+3) := by
    induction work generalizing C with
    | nil => simp [tasks]
    | cons u us ih =>
      simp only [tasks,List.length_append,steps,List.length_replicate,request,List.length_cons,
        List.length_nil,ih,Nat.succ_mul]
      omega
  simp only [requests,start,List.length_append,Growing.setup_length,request,sendTo,List.length_map,
    List.length_cons,List.length_nil,tail,cost]
  omega

theorem nonempty (a b : User m) (xs : List (User m)) (r : Nat) (work : List (User m)) :
    requests a b xs r work ≠ [] := by
  intro eq
  have h := length a b xs r work
  rw [eq,List.length_nil,cost] at h
  omega

theorem limit (judge : Round.Judge (User m) P n) :
    Game.QueryBound (player a b xs r work judge) (cost xs.length r work.length) := by
  rw [←length a b]
  exact Growing.budget _ _

theorem count_challenges (good : (a :: b :: xs).Nodup) :
    challengeCount (history a b xs r rows) = rows.length+1 := by
  have turn (u : User m) (e : Nat) : (turns u e r).countP Query.isChallenge = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_,_,rfl⟩ := turns_only _ _ _ mem
    exact Bool.false_ne_true
  have tail : (records r rows).countP Query.isChallenge = rows.length := by
    induction rows with
    | nil => rfl
    | cons t ts ih =>
      change ((t.entries r ++ records r ts).countP Query.isChallenge) = _
      rw [List.countP_append,ih,Row.entries,List.countP_append,turn]
      exact Nat.add_comm _ _
  have spread : (deliveries a (base xs + 1) (b :: xs)).countP Query.isChallenge = 0 := by
    apply List.countP_eq_zero.mpr
    intro q mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact Bool.false_ne_true
  have prep : (setupLog a b xs).countP Query.isChallenge = 0 := setup_count good
  rw [challengeCount,history,List.countP_append,startLog,List.countP_append,List.countP_append,
    prep,spread,tail]
  exact Nat.add_comm _ _

def Reached (a b : User m) (xs : List (User m)) (r : Nat) (work : List (User m))
    (T : Transcript (User m)) : Prop :=
  ∃ rows, rows.map Row.who = work ∧ T.log = history a b xs r rows ∧ Ordered a b xs r T.dag rows

variable {T : Transcript (User m)}

theorem Reached.safe_iff (all : Reached a b xs r work T) :
    BeePred T.dag k T.log ↔ work = [] ∨ 0 < k ∧ k ≤ r := by
  obtain ⟨rows,rfl,log,track⟩ := all
  rw [log,track.safe_iff,List.map_eq_nil_iff]

theorem Reached.count (all : Reached a b xs r work T) : challengeCount T.log = work.length + 1 := by
  obtain ⟨rows,rfl,log,track⟩ := all
  rw [log,count_challenges track.good,List.length_map]

theorem Reached.together (all : Reached a b xs r work T) (hx : x ∈ work) (hy : y ∈ work)
    (ne : x ≠ y) :
    ∃ i j c d s t, Query.compromise x s ∈ T.log ∧ Query.compromise y t ∈ T.log ∧
      Query.challenge x c i ∈ T.log ∧ Query.challenge y d j ∈ T.log ∧
      s = T.dag.past i ∧ t = T.dag.past j ∧ Concurrent T.dag i j := by
  obtain ⟨rows,rfl,log,track⟩ := all
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hy
  rw [log]
  exact ⟨_,_,_,_,_,_,disclosed ht,disclosed hw,tested ht,tested hw,
    ((track.valid _ ht).past _ le_rfl).symm,((track.valid _ hw).past _ le_rfl).symm,
    track.independent ht hw ne _ _ le_rfl le_rfl⟩

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits n))
    (judge : Round.Judge (User m) P n) (good : (a :: b :: xs).Nodup)
    (members : work ⊆ a :: b :: xs)

include good members

theorem reached (r : Nat) :
    Reached a b xs r work ((D.derived f).game.run (player a b xs r work judge) k w ω) := by
  let A := player a b xs r work judge
  let T := (D.derived f).game.run A k w ω
  obtain ⟨h,used,rows,done,names,valid,conf,_⟩ := run (D.publicInputs ω.1) k r good members
  have vis := done.derived ω.2 w D f ω.1 judge
  have log : T.log = history a b xs r rows := congrArg Transcript.log vis
  have dag : T.dag = h.net.dag := congrArg Transcript.dag vis
  have serial : Serial 1 T.log := serial_derived D f A k w ω
  have actual : Timing.EntryLog T.dag T.log := Timing.entries_derived D k ω w A f
  rw [log] at serial actual
  rw [dag] at actual
  refine ⟨_,names,log,?_⟩
  change Ordered _ _ _ _ T.dag _
  rw [dag]
  exact ⟨good,valid,isolated conf,serial,actual⟩

theorem original (r : Nat) :
    Reached a b xs r work (D.controller.source.game.run (player a b xs r work judge) k w ω) := by
  rw [←D.original_run]
  exact reached D Data.unchanged k w ω judge good members r

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
