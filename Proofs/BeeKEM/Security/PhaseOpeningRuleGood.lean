module

public import Proofs.BeeKEM.Security.PhaseOpeningRuleStep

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

theorem Tracks.start (h : Tracks u d g log) (pos : 0 < c) (up : IsUpdate log c) :
    ∃ e, 0 < e ∧ e ≤ c ∧ Query.update u e ∈ log ∧ (d = some e ∨ e = c) ∧
    ∀ j, 0 < j → j ≤ c → ∀ b, Query.update b j ∈ log → u ≠ b → e ∈ g.past j := by
  by_cases early : ∃ e, d = some e ∧ e ≤ c
  · obtain ⟨e,eq,le⟩ := early
    obtain ⟨yes,turn⟩ := h.issued e eq
    refine ⟨e,yes,le,turn,.inl eq,?_⟩
    intro j pos _ b rot diff
    obtain ⟨a,act,hits⟩ := h.prior j pos b rot diff
    exact Option.some.inj (act.symm.trans eq) ▸ hits
  have alone : ∀ j, 0 < j → j ≤ c → ∀ b, Query.update b j ∈ log → u = b := by
    intro j pos le b rot
    by_contra diff
    obtain ⟨a,act,hits⟩ := h.prior j pos b rot diff
    exact early ⟨a,act,(g.ranked hits).le.trans le⟩
  obtain ⟨b,turn⟩ := up
  obtain rfl := alone c pos le_rfl b turn
  exact ⟨c,pos,le_rfl,turn,.inr rfl,fun j p le b rot diff ↦ (diff (alone j p le b rot)).elim⟩

theorem Tracks.good (h : Tracks x d t.dag t.log) (real : Timing.EntryLog t.dag t.log)
    (marked : Screen.Marked i.val t) : Interval.Good i t := by
  obtain ⟨⟨a,ctr,challenge⟩, up⟩ := marked
  obtain ⟨e,pos,le,turn,known,others⟩ := h.start (Nat.succ_pos _) up
  let lo : Wide.Slot q := ⟨e-1,by omega⟩
  have eq : lo.val+1 = e := Nat.sub_add_cancel pos
  refine .inr ⟨lo,x,Fin.le_def.mpr (by omega),eq.symm ▸ turn,?_,?_,?_,?_⟩
  · intro j lt b rot
    by_contra diff
    have before : j.val+1 < e := by rw [← eq]; exact Nat.succ_lt_succ lt
    exact (before.asymm (t.dag.ranked
      (others _ (Nat.succ_pos _) (before.le.trans le) b rot (Ne.symm diff))))
  · intro j _ ji b rot ne
    rw [eq]
    exact others _ (Nat.succ_pos _) (Nat.succ_le_succ ji) b rot ne
  · intro _ _ _ _ _ _ p _ b add
    rw [eq]
    exact h.signs b x p e add turn pos
  intro b s leak
  by_cases seen : i.val+1 ∈ s
  · exact .inl ⟨seen, fun a j l _ _ add update late ↦ h.signs a b j l add update
      ((Nat.succ_pos _).trans late)⟩
  have no : ¬Later x d b s := mt (h.receipts _ _ _ challenge (Nat.succ_pos _) _ _ leak) seen
  obtain rfl := not_not.mp (fun diff ↦ no (.inl diff))
  have missed : e ∉ s := by
    rcases known with eq | rfl
    · exact fun mem ↦ no (.inr ⟨e,eq,mem⟩)
    · exact seen
  rw [eq]
  exact .inr ⟨rfl, real.later leak pos turn missed⟩

end PublicRule

end Opening
end Proofs.BeeKEM.Security.Live.Phase
