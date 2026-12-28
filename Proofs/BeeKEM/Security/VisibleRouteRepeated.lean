module

public import Proofs.BeeKEM.Security.VisibleRouteHistory
public import Proofs.BeeKEM.Security.SelectLevelsLateKeysLength

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k : Nat}
    (D : Data U Ω P n) (s : Live.State U Ω P) (x : U)

private theorem no_rotation (dark : lit (D.snapshot s k x) = false)
    {i : Nat} (mem : i ∈ s.inbox x) :
    ((D.sample s).net.msg i).rotator.isSome ≠ true := by
  rcases s with ⟨seed,_ | g⟩
  · exact (Finset.notMem_empty _ mem).elim
  intro rot
  have hit : lit (D.snapshot ⟨seed,some g⟩ k x) = true :=
    List.any_eq_true.mpr ⟨g.entry i,(g.mem_history x _).mpr ⟨i,mem,rfl⟩,rot⟩
  exact Bool.noConfusion (dark.symm.trans hit)

private theorem personal_initial (src : D.Sourced s) (dark : lit (D.snapshot s k x) = false)
    {j : Nat} {p : P.PK} (issued : j ∈ (D.sample s).net.issued (s.inbox x) x)
    (key : (D.sample s).net.personal x j = some p) : p = D.initial s.seed x := by
  cases j with
  | zero =>
    rw [Network.personal] at key
    split at key
    · rename_i eq
      exact (Option.some.inj key).symm.trans (src.initial.trans
        (congrArg (D.initial s.seed) eq.symm))
    · contradiction
  | succ i =>
    have mem := (issued_succ_iff.mp issued).1
    have seen := (Archive.inbox D s x).1 mem
    have sent := ((D.sample s).honest i seen).2
    have given := src.action i seen
    cases op : (D.sample s).ops i with
    | add a b pk =>
      rw [op, Action.send] at sent
      rw [op] at given
      simp only [Network.personal,sent,Message.fresh,Option.bind_some] at key
      split at key
      · rename_i owner
        exact (Option.some.inj key).symm.trans
          ((show pk = D.initial s.seed b from given).trans (congrArg (D.initial s.seed) owner))
      · contradiction
    | remove =>
      rw [op, Action.send] at sent
      simp [Network.personal,sent,Message.fresh] at key
    | update =>
      rw [op, Action.send] at sent
      exact (no_rotation D s x dark mem (by rw [sent]; rfl)).elim

theorem repeated (src : D.Sourced s) (dark : lit (D.snapshot s k x) = false) :
    (D.snapshot s k x).held = List.replicate (D.snapshot s k x).held.length
      (D.initial s.seed x,(D.keys s.seed).sk (D.initial s.seed x)) := by
  apply List.eq_replicate_of_mem
  intro pair mem
  rw [Archive.original src,Archive.heldAt] at mem
  split at mem
  · exact List.mem_singleton.mp (List.mem_of_mem_take mem)
  obtain ⟨p,arch,rfl⟩ := List.mem_map.mp mem
  obtain ⟨j,kept,key⟩ := List.mem_filterMap.mp arch
  rw [personal_initial D s x src dark (issued_of_kept kept) key,src.keys]

theorem held_pos (pos : 0 < k) : 0 < (D.snapshot s k x).held.length := by
  change 0 < (D.personalKeys s k x).length
  unfold Data.personalKeys
  split
  · simp [Data.pending,pos]
  split
  · simp [Data.pending,pos]
  rename_i ne
  rw [Network.wallet,List.length_map,LateKeys.length]
  exact lt_min pos (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp ne))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute
