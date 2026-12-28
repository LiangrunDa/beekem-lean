module

public import Proofs.BeeKEMVariants.D1.Paths.AccessReplay
public import Proofs.BeeKEMVariants.D1.Paths.AccessResult

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {s : Site Q M (P z).PK (Bits (bits z))}
open D1Traverse

variable {u : Fin Q} {order : Fin Q → List ℕ}

theorem one_item (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (scheduled : Schedule tr x order (u.val+1)) :
    order u = [i] := by
  have arr := arrival tr hit
  have topo := scheduled u u.val.lt_succ_self
  have gapEq : gap tr x u = {i} := by
    rw [gap,arr.hot past,← tr.old]
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨fun h ↦ h.1.resolve_right h.2,fun eq ↦ ⟨.inl eq,eq.symm ▸ arr.missing⟩⟩
  have list := topo.listed.trans gapEq
  have len := (List.toFinset_card_of_nodup topo.nodup).symm
  rw [list,Finset.card_singleton] at len
  obtain ⟨j,eq⟩ := List.length_eq_one_iff.mp len
  rw [eq] at list ⊢
  simpa using list

theorem applied (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (scheduled : Schedule tr x order (u.val+1)) (e : ℕ → Fin Q) :
    station tr e x order (u.val+1) =
      (station tr e x order u.val).applyOne x (item tr e (u.val+1) i) := by
  rw [station_step,one_item tr hit past scheduled]
  rfl

theorem witnessed (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (row : ((tr.idx u).state.hist.event i).row.isSome)
    (member : Active (tr.idx u).state.hist.dag (tr.idx u).state.hist.event
      ((tr.idx u).state.hist.dag.atEvent i) x)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (unique : Address.Distinct e (tr.base (u.val+1)).state.hist.seen)
    (zero : (e 0).val = 0) (sched : Schedule tr x order (u.val+1)) :
    let old := station tr e x order u.val
    let now := station tr e x order (u.val+1)
    ∃ cell j b q v, now.entry (e i) = some cell ∧
      Ready p tr (Address.project tr.flags e old.packets.cache) (u.val+1) i (arrival tr hit).seen
        x j b q v ∧
      ∀ k, Answer v q (evaluate p tr now e (u.val+1) i x k) k (u.val+1) i x tr p := by
  intro old now
  have arr := arrival tr hit
  have prior := distinct_before tr (q := u) unique
  have before : Stored tr e u.val x ((tr.idx u).state.hist.inbox x) old := by
    rw [tr.old]
    exact running u.isLt.le prior zero (fun b lt ↦ sched b (lt.trans u.val.lt_succ_self))
  have after : Stored tr e (u.val+1) x ((tr.base (u.val+1)).state.hist.inbox x) now :=
    running u.isLt unique zero sched
  obtain ⟨cell,found,live,same,_⟩ := after.localAt i arr.accepted
  have uniq : Address.Distinct e (tr.idx u).state.hist.seen := by rw [tr.old]; exact prior
  have oldHead := same
  rw [arr.roots] at oldHead
  obtain ⟨j,b,q,v,_,ok,_⟩ := D1Traverse.receipt p tr ordinary honest hit row member past
    uniq before.covered before.valid oldHead
  refine ⟨cell,j,b,q,v,found,ok,?_⟩
  intro k
  obtain ⟨_,_,key,_⟩ := member_read tr S k u.isLt unique arr.seen ok.result.key
  have covers := after.covered.mono
    ((tr.base (u.val+1)).state.hist.dag.event_subset
      ((tr.base (u.val+1)).state.hist.localClosed x) arr.accepted)
  rw [evaluate,Site.openAt,found,Option.bind_some,live,ite_eq_left ok.row]
  exact ok.local_read (h := now.packets) u.isLt same covers key

end BeeKEMVariants.Dynamic.D1Access
