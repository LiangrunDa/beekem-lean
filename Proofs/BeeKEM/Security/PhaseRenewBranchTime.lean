module

public import Proofs.BeeKEM.Security.PhaseOpeningRuleReverse
public import Proofs.BeeKEM.Security.PhaseRenewCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

namespace BranchRule

variable {R : Policy m} {pre post tail : List (Query (User m))}
  {c v : Nat} {r : Query (User m)}

theorem eligible_prefix (order : Serial 1 (pre ++ tail)) (up : Query.update x e ∈ pre)
    (pos : 0 < e) : Eligible R (pre ++ tail) x e ↔ Eligible R pre x e := by
  cases e with
  | zero => contradiction
  | succ j =>
    let i : Wide.Slot j := ⟨j,Nat.lt_succ_self _⟩
    obtain ⟨left,right,rfl⟩ := List.mem_iff_append.mp up
    rw [List.append_assoc,List.cons_append] at order ⊢
    have later := before_of_split (i := i) order
    have earlier : Serial 1 (left ++ .update x (j+1) :: right) :=
      Opening.PublicRule.shorter (tail := tail) (by rw [List.append_assoc,List.cons_append]; exact order)
    rw [eligible_iff (i := i) order (by simp [i]),eligible_iff (i := i) earlier (by simp [i]),
      later,before_of_split (i := i) earlier]

theorem prior (order : Serial 1 (pre ++ r :: post))
    (mem : Query.update a e ∈ pre ++ r :: post) (pos : 0 < e)
    (lt : e < issued r) : Query.update a e ∈ pre :=
  Opening.PublicRule.previous order mem pos lt

theorem known {z : Query (User m)} (time : (pre ++ Query.compromise x s :: post).Pairwise Opening.Earlier)
    (mem : z ∈ pre ++ Query.compromise x s :: post) (pos : 0 < issued z)
    (seen : issued z ∈ s) : z ∈ pre := by
  rcases List.mem_append.mp mem with old | later
  · exact old
  rcases List.mem_cons.mp later with rfl | after
  · exact (Nat.lt_irrefl 0 pos).elim
  have pair := (List.pairwise_append.mp time).2.1
  have rel : Opening.Earlier (.compromise x s) z := (List.pairwise_cons.mp pair).1 z after
  exact (Nat.lt_irrefl _ (rel x s rfl pos _ seen)).elim

theorem checkpoint (point : Checkpoint pre c) : Checkpoint (pre ++ tail) c :=
  ⟨point.1.imp fun _ h ↦ h.imp fun _ ask ↦ List.mem_append_left _ ask,
    point.2.1,point.2.2.imp fun _ h ↦ List.mem_append_left _ h⟩

theorem challenge_before (order : Serial 1 (pre ++ tail)) (pos : 0 < e)
    (ask : ∃ z ∈ pre, issued z = e) (up : Query.update x e ∈ pre ++ tail) :
    Query.update x e ∈ pre := by
  obtain ⟨z,mem,id⟩ := ask
  have same : Query.update x e = z := order.unique up (List.mem_append_left _ mem) pos id.symm
  exact same.symm ▸ mem

end BranchRule

end Renew
end Proofs.BeeKEM.Security.Live.Phase
