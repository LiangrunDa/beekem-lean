module

public import Proofs.BeeKEM.Security.LiveWave
public import Proofs.BeeKEM.Security.Snapshot

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k : Nat}
    {D : Data U Ω P n} {x : Ω} {u : U} {p : P.PK}
    {g : Public.Group U P} {s : Option (Public.Group U P)}

theorem Authentic.retained (ok : Authentic (D.publicInputs x) g)
    (mem : p ∈ (D.publicInputs x).retained (some g) k u) :
    p = D.initial x u ∨ ∃ i ∈ g.inbox u, 0 < i ∧ i < g.rank ∧
      (g.net.msg i).Rotates u ∧ p = (D.tape x u i).key 0 := by
  rw [Public.Inputs.retained] at mem
  split at mem
  · exact .inl (List.mem_singleton.mp (List.mem_of_mem_take mem))
  obtain ⟨_ | i, kept, key⟩ := List.mem_filterMap.mp mem
  · rw [Network.personal] at key
    split at key
    · rename_i owner
      exact .inl ((Option.some.inj key).symm.trans
        (ok.initial.trans (congrArg (D.initial x) owner.symm)))
    · contradiction
  have hi := (issued_succ_iff.mp (issued_of_kept kept)).1
  have seen := g.sub u hi
  obtain ⟨pos, src⟩ := ok.history i seen
  rw [Network.personal] at key
  cases msg : g.net.msg i with
  | add a pk =>
    rw [msg, Published] at src
    simp only [msg, Message.fresh, Option.bind_some] at key
    split at key
    · rename_i owner
      exact .inl ((Option.some.inj key).symm.trans
        (src.trans (congrArg (D.initial x) owner)))
    · contradiction
  | remove => simp [msg, Message.fresh] at key
  | update a m ds =>
    rw [msg, Published] at src
    simp only [msg, Message.fresh, Option.bind_some, src, Data.publicInputs,
      Tree.plan_personal] at key
    split at key
    · rename_i owner
      obtain rfl : a = u := owner
      exact .inr ⟨i, hi, pos, lt_nextId seen, by rw [msg]; rfl, (Option.some.inj key).symm⟩
    · contradiction

theorem Verified.retained (ok : Verified (D.publicInputs x) s)
    (mem : p ∈ (D.publicInputs x).retained s k u) :
    p = D.initial x u ∨ ∃ g, s = Option.some g ∧ ∃ i ∈ g.inbox u, 0 < i ∧ i < g.rank ∧
      (g.net.msg i).Rotates u ∧ p = (D.tape x u i).key 0 := by
  cases s with
  | none => exact .inl (List.mem_singleton.mp (List.mem_of_mem_take mem))
  | some g =>
    exact ((ok g rfl).retained mem).imp_right fun found ↦ ⟨g, rfl, found⟩

end Proofs.BeeKEM.Security.Live.Wave
