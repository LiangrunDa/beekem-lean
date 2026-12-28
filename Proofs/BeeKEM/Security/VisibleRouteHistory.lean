module

public import Proofs.BeeKEM.Security.VisibleRoute
public import Proofs.BeeKEM.Security.GeneralRosterExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

theorem lit_iff {U Ω : Type} [DecidableEq U] {P : Suite} {n k : Nat}
    {s : Live.State U Ω P} {v : BeeKEM.Sample U P} {g : DAG} {qs : List (Query U)}
    (D : Data U Ω P n) (later : Extends (D.sample s) v) (log : Roster.Aligned v g qs)
    (x : U) : lit (D.snapshot s k x) = true ↔ ∃ i ∈ s.inbox x, IsUpdate qs i := by
  rcases s with ⟨seed,_|group⟩
  · simp [lit, Data.snapshot, State.inbox]
  change (group.history x).any (fun e ↦ e.msg.rotator.isSome) = true ↔
    ∃ i ∈ group.inbox x, IsUpdate qs i
  have agree (i : Nat) (hi : i ∈ group.inbox x) :
      (group.entry i).msg.rotator.isSome = true ↔ IsUpdate qs i := by
    obtain ⟨seen,eq⟩ := later.retained i (group.sub x hi)
    change v.net.msg i = (group.entry i).msg at eq
    rw [← eq, IsUpdate]
    simp only [log.rotate_iff seen]
    cases v.net.msg i <;> simp [Message.rotator, Message.Rotates]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e,mem,lit⟩
    obtain ⟨i,hi,rfl⟩ := (group.mem_history x e).mp mem
    exact ⟨i,hi,(agree i hi).mp lit⟩
  rintro ⟨i,hi,up⟩
  exact ⟨_,(group.mem_history x _).mpr ⟨i,hi,rfl⟩,(agree i hi).mpr up⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
