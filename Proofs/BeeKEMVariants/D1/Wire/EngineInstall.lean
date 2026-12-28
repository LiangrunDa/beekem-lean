module

public import Proofs.BeeKEMVariants.D1.Wire.EngineRAM

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open D1Traverse.Address

variable {Q M : ℕ} {m : ℕ → Patch Word Word} {e : ℕ → Fin Q} {s : View}
    {ram : Memory} {i : ℕ}

theorem Resident.add (ok : Resident (view ram) e M m s) (space : Space ram Q M)
    (inj : Distinct e (insert i s)) :
    Resident (view (install (e i) ram (m i)).val) e M m (insert i s) := by
  intro j mem o lim p got
  by_cases eq : i=j
  · subst j
    exact install_hit space _ _ lim got
  have ne : e i ≠ e j := fun h ↦ eq (inj i (Finset.mem_insert_self ..) j mem h)
  rw [install_other ram ne]
  exact ok j ((Finset.mem_insert.mp mem).resolve_left (Ne.symm eq)) o lim p got

def load : List (Fin Q × Patch Word Word) → Memory → Codec.Meter Memory
  | [],ram => ⟨ram,1⟩
  | (x,p)::ps,ram =>
    let t := install x ram p
    let r := load ps t.val
    ⟨r.val,t.ticks+r.ticks+6⟩

theorem load_cost (fs : List (Fin Q × Patch Word Word)) (ram : Memory) :
    (load fs ram).ticks = 16*(fs.map (fun e ↦ e.2.length)).sum + 7*fs.length + 1 := by
  induction fs generalizing ram with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨x,p⟩ := f
    simp only [load,ih,install_ticks,List.map_cons,List.sum_cons,List.length_cons]
    omega

def files (e : ℕ → Fin Q) (m : ℕ → Patch Word Word) (is : List ℕ) :=
  is.map fun i ↦ (e i,m i)

theorem loaded (is : List ℕ) (space : Space ram Q M)
    (ok : Resident (view ram) e M m s)
    (inj : Distinct e (is.toFinset ∪ s)) :
    let v := (load (files e m is) ram).val
    Space v Q M ∧ Resident (view v) e M m (is.toFinset ∪ s) := by
  induction is generalizing s ram with
  | nil =>
    rw [List.toFinset_nil,Finset.empty_union]
    exact ⟨space,ok⟩
  | cons j js ih =>
    have eq : (j::js).toFinset ∪ s = js.toFinset ∪ insert j s := by
      ext i
      simp only [Finset.mem_union,Finset.mem_insert,List.mem_toFinset,List.mem_cons]
      tauto
    rw [eq] at inj ⊢
    have keep : Distinct e (insert j s) :=
      fun i hi k hk ↦ inj i (Finset.mem_union_right _ hi) k (Finset.mem_union_right _ hk)
    exact ih (install_space space _ _) (ok.add space keep) inj

theorem start (space : Space ram Q M) {is : List ℕ} (covers : is.toFinset = s)
    (inj : Distinct e s) (m : ℕ → Patch Word Word) :
    Resident (view (load (files e m is) ram).val) e M m s := by
  have ok : Resident (view ram) e M m ∅ := by intro j hj; simp at hj
  have le : Distinct e (is.toFinset ∪ ∅) := by rwa [covers,Finset.union_empty]
  have hit := (loaded is space ok le).2
  rwa [covers,Finset.union_empty] at hit

end BeeKEMVariants.Dynamic.D1Wire.Engine
