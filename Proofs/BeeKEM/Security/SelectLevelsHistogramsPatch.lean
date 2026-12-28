module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsOrbit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

abbrev Patch (q h r : Nat) := Fin r → Slot q × Fin (h+1)

theorem patch_card (q h r : Nat) :
    Fintype.card (Patch q h r) = ((q+1)*(h+1))^r := by
  simp only [Patch,Slot,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]

def entry (j : Slot q) (a : Slot q × Fin (h+1)) :=
  if a.1 = j then a.2.val else 0

def extra (p : Patch q h r) (j : Slot q) :=
  univ.sup fun n ↦ entry j (p n)

noncomputable def listRows (r : Nat) (S : Finset (Slot q)) (L : Slot q → Fin (h+1)) :
    Patch q h r := fun n ↦
  if hn : n.val < S.card then
    let j := S.equivFin.symm ⟨n.val,hn⟩
    (j.val,L j.val)
  else (0,0)

theorem extra_rows {S : Finset (Slot q)} (small : S.card ≤ r) (L : Slot q → Fin (h+1))
    (j : Slot q) :
    extra (listRows r S L) j = if j ∈ S then (L j).val else 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro n _
    by_cases hn : n.val < S.card
    · let u := S.equivFin.symm ⟨n.val,hn⟩
      rw [listRows,dite_eq_left hn]
      change entry j (u.val,L u.val) ≤ _
      by_cases eq : u.val = j
      · subst j
        simp [entry,u.property]
      simp [entry,eq]
    simp [listRows,hn,entry]
  by_cases mem : j ∈ S
  · let u : ↥S := ⟨j,mem⟩
    let n := Fin.castLE small (S.equivFin u)
    have eq : listRows r S L n = (j,L j) := by
      have hn : n.val < S.card := (S.equivFin u).isLt
      rw [listRows,dite_eq_left hn]
      change ((S.equivFin.symm (S.equivFin u)).val,L (S.equivFin.symm (S.equivFin u)).val) = _
      rw [Equiv.symm_apply_apply]
    have le := le_sup (f := fun n ↦ entry j (listRows r S L n)) (mem_univ n)
    simpa [eq,entry,mem,extra] using le
  simp [mem]

def move (g : Group m q) (p : Patch q h r) : Patch q h r :=
  fun n ↦ (g.2.symm (p n).1,(p n).2)

theorem move_injective (g : Group m q) :
    Function.Injective (move (h := h) (r := r) g) := by
  intro p v eq
  funext n
  obtain ⟨a,b⟩ := Prod.mk.inj (congrFun eq n)
  exact Prod.ext (g.2.symm.injective a) b

theorem extra_move (g : Group m q) (p : Patch q h r) (j : Slot q) :
    extra (move g p) j = extra p (g.2 j) := by
  simp only [extra,move,entry,Equiv.symm_apply_eq]

def repair (p : Patch q h r) (c : Seed m q d) : Seed m q h :=
  (c.1,fun j ↦ ⟨min h (max (c.2 j).val (extra p j)),Nat.lt_succ_of_le (min_le_left _ _)⟩)

theorem repair_move (g : Group m q) (p : Patch q h r) (c : Seed m q d) :
    repair (move g p) (act g c) = act g (repair p c) :=
  Prod.ext rfl (funext fun j ↦ Fin.ext (by simp only [repair,act,extra_move]))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
