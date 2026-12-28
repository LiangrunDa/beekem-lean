module

public import Proofs.BeeKEM.PPT.Frontier.BeaconBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon

open Live

theorem held {U : Type} [DecidableEq U] {P : Suite} {I : Public.Inputs U P}
    {s : Option (Public.Group U P)} (old : Before.empty s) (auth : Wave.Verified I s)
    {k : Nat} {u : U} {p : P.PK} (mem : p ∈ I.retained s k u) : p = I.initial u := by
  have pending (h : p ∈ [I.initial u].take k) := List.mem_singleton.mp (List.mem_of_mem_take h)
  cases s with
  | none => exact pending mem
  | some g =>
    rw [Public.Inputs.retained] at mem
    split at mem
    · exact pending mem
    have valid := auth g rfl
    obtain ⟨_ | d,kept,key⟩ := List.mem_filterMap.mp mem
    · rw [Network.personal] at key
      split at key
      · rename_i owner
        exact (Option.some.inj key).symm.trans (valid.initial.trans (congrArg I.initial owner.symm))
      contradiction
    have seen := g.sub u (issued_succ_iff.mp (issued_of_kept kept)).1
    have source := (valid.history d seen).2
    cases msg : g.net.msg d with
    | add a pk =>
      rw [msg,Wave.Published] at source
      simp only [Network.personal,msg,Message.fresh,Option.bind_some] at key
      split at key
      · rename_i owner
        exact (Option.some.inj key).symm.trans (source.trans (congrArg I.initial owner))
      contradiction
    | remove => simp [Network.personal,msg,Message.fresh] at key
    | update =>
      have off := old d
      simp [Network.isUpdate,msg] at off

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Beacon
