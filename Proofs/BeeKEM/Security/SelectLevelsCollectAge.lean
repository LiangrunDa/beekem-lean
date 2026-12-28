module

public import Proofs.BeeKEM.Security.SelectLevelsCollectPast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

def Prior (qs : List (Query U)) (j : Nat) : Prop :=
  ∀ x y i, Query.add x y i ∈ qs → 0 < i → i < j

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
  (ω : Coins Ω (Bits n))

theorem issued (st : Backend U Ω P) (x y : U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st (.add x y) (resulting (.add x y) b)
    0 < ans.op → ans.op < ans.state.1.1.rank := by
  rcases st with ⟨⟨⟨seed,_|g⟩,used⟩,j⟩
  · exact fun pos ↦ (Nat.not_lt_zero 0 pos).elim
  change let ans := (D.transition k ⟨seed,some g⟩ (.add x y)).answer
         0 < ans.op → ans.op < ans.state.rank
  rw [Data.transition]
  unfold Data.issue
  split
  · rename_i ok
    have eq := g.publish_rank _ ((g.permitted_iff _).mp ok).1
    exact fun _ ↦ lt_of_lt_of_eq (Nat.lt_succ_self _) eq.symm
  exact fun pos ↦ (Nat.not_lt_zero 0 pos).elim

variable {D ω} {st : Backend U Ω P} {v : Observe.State U}

theorem Prior.step (old : Prior v.log st.1.1.rank) (fit : Observe.Fits D ω.1 st.1.1 v v.log)
    (f : Transform Ω n) (k : Nat) (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    Prior (Observe.step v r).value.log ans.state.1.1.rank := by
  intro ans x y i mem pos
  rw [(fit.step (st := st) f k r b).log] at mem
  rcases List.mem_append.mp mem with earlier|now
  · exact (old x y i earlier pos).trans_le (progress D f k ω st r b).grows
  have eq := List.mem_singleton.mp now
  cases r with
  | add u z =>
    obtain ⟨rfl,rfl,rfl⟩ := Query.add.inj eq
    exact issued D f k ω st _ _ b pos
  | _ => contradiction

omit [DecidableEq U] in
theorem Prior.extra {qs : List (Query U)} {x : U} {s : View} (old : Prior qs j) :
    Prior (qs ++ [.compromise x s]) j := by
  intro a b i h
  exact old a b i (by simpa using h)

theorem Prior.count {qs : List (Query U)} {x : U} {s : View} {c : Nat}
    (old : Prior qs j) (late : c < j) (see : j ∈ s) :
    1 ≤ LateKeys.rotations (qs ++ [.update x j]) s x c := by
  have last : Scan.lastAdd (qs ++ [.update x j]) s x < j := by
    have pos := lt_of_le_of_lt (Nat.zero_le _) late
    apply (Scan.lastAdd_lt pos).mpr
    intro i _ a mem
    by_cases hi : 0 < i
    · exact old a x i (by simpa using mem) hi
    omega
  apply Finset.card_pos.mpr
  exact ⟨j,Finset.mem_filter.mpr ⟨see,max_lt late last,Scan.mem_updates.mpr (by simp)⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
