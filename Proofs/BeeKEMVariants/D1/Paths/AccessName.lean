module

public import Proofs.BeeKEMVariants.D1.Paths.AccessReplay
public import Proofs.BeeKEMVariants.D1.Tables.MaintainedRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Head.LocalName
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}

abbrev Label (M : ℕ) := Name (Fin M)

def code (Q : ℕ) (nm : Label M) := nm.1.val*(Q+2)+nm.2

theorem code_eq (nm : Label M) (ok : nm.2 < Q+2) :
    code Q nm = (slot (M := Q+1) nm.1 ⟨nm.2,ok⟩).val := by rw [slot_val]; rfl

theorem code_injective {l r : Label M} (left : l.2 < Q+2) (right : r.2 < Q+2)
    (eq : code Q l = code Q r) : l = r := by
  rw [code_eq l left,code_eq r right] at eq
  obtain ⟨fst,snd⟩ := slot_inj.mp (Fin.ext eq)
  exact Prod.ext fst (congrArg Fin.val snd)

structure Directory (Q M : ℕ) where
  index : Array (Option (Fin Q))

def Directory.empty (Q M : ℕ) : Directory Q M := ⟨Array.replicate (M*(Q+2)) none⟩

def Directory.find (d : Directory Q M) (name : Label M) :=
  if name.2 < Q+2 then get d.index (code Q name) else none

def Directory.insert (d : Directory Q M) (name : Label M) (id : Fin Q) : Directory Q M :=
  if name.2 < Q+2 then ⟨d.index.setIfInBounds (code Q name) (some id)⟩ else d

noncomputable section

theorem seen_bound (le : n ≤ Q) :
    (tr.base n).state.hist.seen.card ≤ Q := by
  have sub : (tr.base n).state.hist.seen ⊆ Finset.Icc 1 Q := by
    intro j mem
    obtain ⟨_,_,born,_⟩ := (tr.sound n le).old mem
    exact Finset.mem_Icc.mpr (D1Traverse.bounded born)
  exact (Finset.card_le_card sub).trans (by simp)

theorem counter_bound (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen) :
    (Head.LocalName.address (tr.base n).state i).2 < Q+2 := by
  let st := (tr.base n).state
  let nm := Head.LocalName.address st i
  have hit : st.index nm.1 nm.2 = some i := (address_iff (tr.sound n le).valid).mpr ⟨mem,rfl⟩
  obtain ⟨creator,_,row⟩ := Option.bind_eq_some_iff.mp hit
  have width := (History.index_bounds row).2.trans (st.hist.count_le creator nm.1)
  exact width.trans_lt (Nat.succ_lt_succ (Nat.lt_succ_of_le (seen_bound (tr := tr) le)))

structure Indexed (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (n : ℕ) (ids : View)
    (d : Directory Q M) : Prop where
  size : d.index.size = M*(Q+2)
  found : ∀ j ∈ ids, d.find (Head.LocalName.address (tr.base n).state j) = some (e j)

variable {d : Directory Q M}

theorem Indexed.insert (ok : Indexed tr e n ids d) (le : n ≤ Q)
    (sub : insert i ids ⊆ (tr.base n).state.hist.seen) :
    Indexed tr e n (insert i ids)
      (d.insert (Head.LocalName.address (tr.base n).state i) (e i)) := by
  have seen := sub (Finset.mem_insert_self ..)
  have bound := counter_bound le seen
  let nm := Head.LocalName.address (tr.base n).state i
  have room : code Q nm < d.index.size := by
    rw [ok.size,code_eq _ bound]
    exact Fin.isLt _
  rw [Directory.insert,ite_eq_left bound]
  refine ⟨by simp [ok.size],?_⟩
  intro j hj
  have jb := counter_bound le (sub hj)
  rw [Directory.find,ite_eq_left jb]
  dsimp only
  rw [get_write _ _ _ room]
  by_cases eq : j = i
  · subst j
    rw [Function.update_self]
  have ne : code Q (Head.LocalName.address (tr.base n).state j) ≠ code Q nm :=
    fun h ↦ eq (address_injective (tr.sound n le).valid (sub hj) seen (code_injective jb bound h))
  have old := ok.found _ ((Finset.mem_insert.mp hj).resolve_left eq)
  rw [Directory.find,ite_eq_left jb] at old
  rw [Function.update_of_ne ne]
  exact old

end
end BeeKEMVariants.Dynamic.D1Access
