module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialBatch

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ} {s u : View} {g : History (Fin M)}

namespace Local

variable {c : Book M} {h : Header (Fin M)}

theorem delivered {source : Meta.Item M → Prop} {a : Book M} {d : Depot M} (ok : a.Valid)
    (agree : Directory.Depot.Layout a d) (ps : List (Meta.Item M))
    (law : Directory.Archive.Consistent source) (orig : Directory.Archive.Origin source a)
    (actual : ∀ p ∈ ps, source p)
    (done : (a.applyAll ps).1.isSome) :
    (d.applyAll ps).1 = some (ps.foldl pushOne d) ∧
    (d.applyAll ps).2 ≤ 54 * Directory.Archive.charged ps + 1 := by
  induction ps generalizing a d with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p ps ih =>
    obtain ⟨step,valid⟩ := Directory.Depot.dispatch_eq agree ok p
    have reg := Directory.Archive.dispatch_spec ok orig law
      (actual p (List.mem_cons_self ..))
    rw [Directory.Archive.applyAll] at done
    have yes : (a.dispatch p).success = true := by
      by_contra bad
      rw [ite_eq_right bad] at done
      contradiction
    rw [ite_eq_left yes] at done
    obtain ⟨after,price⟩ := ih valid step.layout reg.origin
      (fun y mem ↦ actual y (List.mem_cons_of_mem _ mem)) done
    simp only [Directory.Depot.applyAll,step.success,yes,ite_true]
    refine ⟨after,?_⟩
    rw [step.frames,Directory.Archive.charged,List.map_cons,List.sum_cons]
    have paid := reg.cost
    have refs := Directory.Archive.refs_le p
    unfold Directory.Archive.charged at price
    omega

theorem cost (p : Meta.Item M) : Directory.wireBits (record p) ≤ Directory.wireBits p := by
  rw [Directory.wireBits,record_id,Directory.wireBits]
  apply Nat.add_le_add_left
  cases p with
  | aux _ => exact le_rfl
  | real h =>
    rw [record]
    split
    · exact le_rfl
    exact Nat.zero_le _

theorem charged (ps : List (Meta.Item M)) :
    Directory.Archive.charged (ps.map record) ≤ Directory.Archive.charged ps := by
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => exact Nat.add_le_add (cost p) ih

theorem stored (q : Fin Q) (x : Fin M) :
    let out := (store tr q.val x).applyAll (batch tr q x)
    out.1 = some (store tr (q.val+1) x) ∧
    out.2 ≤ 54 * Directory.Archive.charged (incoming tr q x) + 1 ∧
    (batch tr q x).length = HotWire.committed tr q x := by
  have prev := good tr q.isLt (Nat.le_succ q.val) x
  have done := (extend tr q.isLt (Nat.lt_succ_self q.val) prev).1
  have all : ∀ p ∈ batch tr q x, pool tr (q.val+1) p := by
    intro p hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    rw [Finset.mem_sort] at hi
    have seen := (tr.base (q.val+1)).state.hist.sub x (Finset.mem_sdiff.mp hi).1
    exact ⟨_,(issued tr q.isLt seen).1,rfl⟩
  have step := delivered prev.valid (layout tr q.val x) (batch tr q x) (consistent tr q.isLt)
    prev.source all (by rw [done]; rfl)
  refine ⟨?_,step.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (charged (incoming tr q x))) 1),?_⟩
  · rw [step.1,store,store,append,List.foldl_append]
  rw [batch,List.length_map,incoming,list,List.length_map,Finset.length_sort,
    fresh,HotWire.committed,tr.old]

theorem bit (last : n ≤ Q) (x : Fin M) (a : Name (Fin M)) :
    Known (cache tr n x).cache (.inl a) ↔ D1Paid.done (D1Paid.received (tr.base n).state x) a := by
  rw [(good tr last le_rfl x).known,D1Paid.done,decide_eq_true_eq,
    D1Paid.received,Finset.mem_image]
  simp only [contains,Sum.inl.injEq,eq_comm]

theorem skipped (denied : (tr.idx q).plan (tr.cmd q) = .deny) (x : Fin M) :
    store tr (q.val+1) x = store tr q.val x := by
  have zero : batch tr q x = [] := List.length_eq_zero_iff.mp
    ((stored tr q x).2.2.trans (HotWire.none_added tr (HotWire.refused tr denied) x))
  rw [store,append,zero,List.append_nil]
  rfl

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
