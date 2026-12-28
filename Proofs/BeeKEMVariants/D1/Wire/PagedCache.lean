module

public import Proofs.BeeKEMVariants.D1.Wire.PagedSlots

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α β γ A : Type} {Q M i : ℕ} {q : Fin Q}
    {a : Variants.C1.Event (Fin M)} {is : List ℕ}

def accept (M : ℕ) (known : Bool) (s : Book α) (ps : List (ℕ × α)) :
    Codec.Meter (Book α) :=
  if known then ⟨s,2⟩ else
    let t := append M s ps
    ⟨t.val,t.ticks+2⟩

theorem accept_cost (M : ℕ) (known : Bool) (s : Book α) (ps : List (ℕ × α)) :
    let r := accept M known s ps
    let k := (!known).toNat
    r.val.size = s.size+k ∧
      bins r.val = bins s+k*(2*ps.length+3) ∧
      r.ticks = 2+k*(60*ps.length+45) := by
  cases known
  · simp [accept,bins,append,(make_cost ..).2.1,(make_cost ..).2.2]
    omega
  simp [accept]

def catalog (M : ℕ) (m : ℕ → List (ℕ × α)) (is : List ℕ) :=
  (load M #[] ((first is).map m)).val

theorem catalog_step (M : ℕ) (m : ℕ → List (ℕ × α)) (is : List ℕ) (j : ℕ) :
    (accept M (decide (j ∈ is)) (catalog M m is) (m j)).val = catalog M m (is++[j]) := by
  apply Array.toList_inj.mp
  by_cases mem : j ∈ is
  · simp [catalog,accept,mem,first_step]
  simp [catalog,accept,append,mem,first_step,entries]

theorem catalog_size (M : ℕ) (m : ℕ → List (ℕ × α)) (is : List ℕ) :
    let t := catalog M m is
    t.size = is.toFinset.card ∧
      bins t = 2*volume ((first is).map m)+3*is.toFinset.card := by
  obtain ⟨len,n,_⟩ := tally M #[] ((first is).map m)
  have eq := List.toFinset_card_of_nodup (first_once is)
  rw [first_set] at eq
  simpa only [catalog,Array.size_empty,Nat.zero_add,List.length_map,eq,
    show bins (#[] : Book α) = 0 by rfl] using And.intro len n

theorem catalog_read {m : ℕ → List (ℕ × α)} (mem : i ∈ is)
    (ok : Supported M (m i)) (o : ℕ) :
    get M (catalog M m is) ((first is).idxOf i) o = (m i).lookup o := by
  have lt : (first is).idxOf i < (first is).length := List.idxOf_lt_length_iff.mpr
    (by simpa [first] using mem)
  have h : (first is).idxOf i < ((first is).map m).length := by simpa
  have eq : ((first is).map m)[(first is).idxOf i] = m i := by
    rw [List.getElem_map,List.getElem_idxOf lt]
  rw [catalog,find h (eq.symm ▸ ok),eq]

abbrev Storage := Book (Packet Word Word)

def inspect (M : ℕ) (s : Storage) : Bank Q :=
  fun r ↦ (get M s r.1.val r.2).bind Packet.recipient

theorem visible (f : α → Word) (g : γ → Word) (tr : Trace Q M α β γ A)
    (pub : tr.Posted q a) (all : is.toFinset = inbox tr q a) :
    let e := number q (first is)
    let m := oldPackets f g tr q a.author
    let s := catalog M m is
    Slots tr q a e ∧ (e (tr.idx q).state.hist.rank).val = s.size ∧
      Loaded f g tr q a e (inspect M s) := by
  have cover := (first_set is).trans all
  obtain ⟨ok,fresh⟩ := distinct tr pub (first_once is) cover
  refine ⟨ok,?_,?_⟩
  · rw [fresh,(catalog_size ..).1,← List.toFinset_card_of_nodup (first_once is),first_set]
  intro j mem o _ p lookup
  have member : j ∈ is := List.mem_toFinset.mp (all.symm ▸ mem)
  dsimp only [inspect]
  rw [ticket q (limit tr pub (first_once is) cover),catalog_read member (prior f g tr mem),lookup]
  rfl

end BeeKEMVariants.Dynamic.D1Wire.Paged
