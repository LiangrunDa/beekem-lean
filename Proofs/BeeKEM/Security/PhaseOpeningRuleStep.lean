module

public import Proofs.BeeKEM.Security.PhaseOpeningRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace PublicRule

open Wide.Select.Common.Pack

variable {U : Type} {d : Option Nat} {u y : U} {r z : Query U}
    {log : List (Query U)} {j₀ : Nat} {flag : Bool}

variable [DecidableEq U]

theorem move_keep (eq : d = some e) : move u d r flag = some e := by
  rw [eq]
  rfl

theorem earlier (time : (log ++ [r]).Pairwise Earlier)
    (old : Query.compromise y s ∈ log) (need : Later u (move u d r flag) y s) :
    Later u d y s := by
  rcases need with diff | ⟨id,active,seen⟩
  · exact .inl diff
  rcases chose u d r flag with same | ⟨e,_,eq,pos,rfl⟩
  · exact .inr ⟨id,same.symm.trans active,seen⟩
  obtain rfl := Option.some.inj (eq.symm.trans active)
  have impossible := (List.pairwise_append.mp time).2.2 _ old _ List.mem_cons_self _ _ rfl pos _ seen
  exact (Nat.lt_irrefl _ impossible).elim

theorem Tracks.extend (h : Tracks u d g log) (ok : allows u d g log r = true)
    (order : Serial 1 (log ++ [r])) (time : (log ++ [r]).Pairwise Earlier)
    (flag : Bool) : Tracks u (move u d r flag) g (log ++ [r]) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e active
    rcases chose u d r flag with same | ⟨f,_,eq,pos,rfl⟩
    · obtain ⟨pos,seen⟩ := h.issued e (same.symm.trans active)
      exact ⟨pos,List.mem_append_left _ seen⟩
    obtain rfl := Option.some.inj (eq.symm.trans active)
    exact ⟨pos,by simp⟩
  · intro j pos b up diff
    rw [List.mem_append,List.mem_singleton] at up
    have prior : ∃ e, d = some e ∧ e ∈ g.past j := by
      rcases up with old | eq
      · exact h.prior j pos b old diff
      rw [allows,Bool.and_eq_true] at ok
      exact sender_ok ok.1 eq.symm pos diff
    obtain ⟨e,active,seen⟩ := prior
    exact ⟨e,move_keep active,seen⟩
  · intro a b i l add rot pos
    rw [List.mem_append,List.mem_singleton] at add rot
    rcases add with left | rfl <;> rcases rot with right | same
    · exact h.signs _ _ _ _ left right pos
    · subst r
      obtain ⟨c,_,le,gt⟩ := Passing.separate order
      exact lt_of_le_of_lt (le _ left) (gt _ List.mem_cons_self pos)
    · rw [allows_sign ok pos right]
      exact pos
    · contradiction
  intro a c i challenge pos b s leak need
  rw [List.mem_append,List.mem_singleton] at challenge leak
  rcases challenge with old | rfl <;> rcases leak with prev | same
  · exact h.receipts _ _ _ old pos _ _ prev (earlier time prev need)
  · subst r
    apply allows_leak ok pos old
    cases d <;> exact need
  · exact allows_read ok pos prev (earlier time prev need)
  · contradiction

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
