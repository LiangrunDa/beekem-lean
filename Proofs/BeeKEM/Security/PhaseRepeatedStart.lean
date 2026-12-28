module

public import Proofs.BeeKEM.Security.PhaseWindowBranch
public import Proofs.BeeKEM.Security.LiveGrowingResponses
public import Proofs.BeeKEM.Security.LiveGrowingScope
public import Proofs.BeeKEM.Security.PhaseBits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat) {g : Public.Group U P}

def count (s : Public.State U P) (x : U) := s.1.elim 0 fun d ↦ d.count x

theorem send_count (s : Public.State U P) (u x : U) (c : Nat) (us : List U) :
    count (feed I k s (sendTo u c us)) x = count s x := by
  induction us generalizing s with
  | nil => rfl
  | cons y us ih =>
    change count (feed I k (I.plain k s (.deliver u c y)).state (sendTo u c us)) x = _
    rw [ih]
    rcases s with ⟨_ | p,used⟩
    · rfl
    change (p.deliver u c y).state.elim _ _ = _
    unfold Public.Group.deliver
    split
    · rfl
    split
    · split <;> rfl
    · rfl

theorem exchange_count (s : Public.State U P) (a b x : U) (e : Nat) (xs : List U) :
    count (feed I k s (exchange a b xs e)) x = count s x := by
  rw [exchange,feed_append,send_count,send_count]

theorem pair_count (h : Prepared a b xs g) :
    count (feed I k (some g, ∅) (pair a b (xs.length+4))) a = xs.length+5 := by
  have first := h.waiting
  have next := first.next I
  have nb : b ≠ a := fun eq ↦ (List.nodup_cons.mp h.distinct).1 (by simp [eq])
  have cnt : (Round.post I g a).count b = 0 :=
    (other_count nb (Round.message I g a)).trans (h.others b nb)
  have left : xs.length+4+1 = g.count a + 1 := congrArg Nat.succ (h.count.trans h.rank).symm
  have right : 1 = (Round.post I g a).count b + 1 := congrArg Nat.succ cnt.symm
  have eq : pair a b (xs.length+4) =
      request a (g.count a+1) ++ request b ((Round.post I g a).count b+1) :=
    congrArg₂ (· ++ ·) (congrArg (request a) left) (congrArg (request b) right)
  rw [eq]
  simp only [request, List.cons_append, List.nil_append, feed, List.foldl_cons, List.foldl_nil,
    first.publish I k, first.challenge I k, next.publish I k, next.challenge I k]
  exact (other_count nb.symm (Round.message I (Round.post I g a) b)).trans
    ((g.count_new a (Round.message I g a)).trans left.symm)

theorem after_first (good : (a :: b :: xs).Nodup) :
    ∃ v d, Run I k (none, ∅) (firstPhase a b xs)
      (some d, used a b (xs.length+4)) (firstLog a b xs) ∧
      Joined a b xs v (xs.length+4) d ∧ d.count a + 1 = d.rank := by
  obtain ⟨p,start,hp⟩ := prepare I k good
  obtain ⟨v,d,run,h⟩ := first I k good
  refine ⟨v,d,run,h,?_⟩
  have eq := congrArg (fun s ↦ count s a) run.state
  dsimp only [firstPhase] at eq
  rw [feed_append,exchange_count,feed_append,start.state,pair_count I k hp] at eq
  exact (congrArg Nat.succ eq.symm).trans h.next.symm

theorem rotate_count (a : U) (r : Nat) : (rotate I g a r).count a = g.count a + r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    exact ((rotate I g a r).count_new a _).trans (congrArg Nat.succ ih)

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
