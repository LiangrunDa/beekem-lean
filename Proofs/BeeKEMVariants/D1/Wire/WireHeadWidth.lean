module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadBill

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M u l : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def Fits (u : ℕ) (xs : List ℕ) : Prop := ∀ i ∈ xs, i ≤ u

@[simp] theorem fits_nil : Fits u [] := by simp [Fits]

@[simp] theorem fits_cons (i : ℕ) (xs : List ℕ) :
    Fits u (i :: xs) ↔ i ≤ u ∧ Fits u xs := by simp [Fits]

@[simp] theorem fits_append (xs ys : List ℕ) :
    Fits u (xs ++ ys) ↔ Fits u xs ∧ Fits u ys := by
  simp only [Fits,List.mem_append]
  constructor
  · exact fun h ↦ ⟨fun i m ↦ h i (.inl m),fun i m ↦ h i (.inr m)⟩
  · rintro ⟨a,b⟩ i (m | m)
    · exact a i m
    exact b i m

theorem fits_flat {xs : List α} {f : α → List ℕ}
    (ok : ∀ x ∈ xs, Fits u (f x)) : Fits u (xs.flatMap f) := by
  intro i mem
  obtain ⟨x,hx,hi⟩ := List.mem_flatMap.mp mem
  exact ok _ hx i hi

theorem Fits.bound {xs : List ℕ} (ok : Fits u xs) : widest xs ≤ width u := by
  apply width_mono
  induction xs with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    rw [List.foldr_cons]
    rw [fits_cons] at ok
    exact max_le ok.1 (ih ok.2)

variable (anchor : Fin M)

theorem address_fits (m : M ≤ u) (name : Head.LocalName.Name (Fin M)) (n : name.2 ≤ u) :
    Fits u ((address anchor).put name) := by
  change Fits u [name.1.val,name.2]
  exact (fits_cons ..).mpr ⟨name.1.isLt.le.trans m,(fits_cons ..).mpr ⟨n,fits_nil⟩⟩

theorem reference_fits (m : M ≤ u) (x : Head.LocalName.Ref (Fin M))
    (n : x.elim Prod.snd id ≤ u) : Fits u ((reference anchor).put x) := by
  have pos := anchor.isLt
  cases x with
  | inl name =>
    exact (fits_cons ..).mpr ⟨Nat.zero_le _,address_fits anchor m name n⟩
  | inr i =>
    change Fits u [1,i]
    exact (fits_cons ..).mpr ⟨by omega,(fits_cons ..).mpr ⟨n,fits_nil⟩⟩

theorem heads_fits (m : M ≤ u) (h : Head.LocalName.Header (Fin M))
    (name : h.name.2 ≤ u) (num : h.refs.length ≤ u)
    (refs : ∀ x ∈ h.refs, x.elim Prod.snd id ≤ u) :
    Fits u ((heads anchor).put h) := by
  change Fits u ((address anchor).put h.name ++ h.refs.length :: h.refs.flatMap (reference anchor).put)
  rw [fits_append,fits_cons]
  exact ⟨address_fits anchor m h.name name,num,
    fits_flat (fun x mem ↦ reference_fits anchor m x (refs _ mem))⟩

theorem operation_fits (m : M ≤ u) (g : Variants.C1.History (Fin M))
    (a : Variants.C1.Event (Fin M)) (hs : (g.inbox a.author).card ≤ u) :
    Fits u ((operations anchor).put (operation g a)) := by
  have pos : 1 ≤ u := by have := anchor.isLt; omega
  have remove (x : Fin M) := (Finset.card_le_card
    (show Threshold.removals g.event (g.inbox a.author) x ⊆ g.inbox a.author from
      Finset.filter_subset _ _)).trans hs
  have join (x : Fin M) := (Finset.card_le_card
    (show Threshold.activations g.event (g.inbox a.author) x ⊆ g.inbox a.author from
      Finset.filter_subset _ _)).trans hs
  have tau (x : Fin M) := (Threshold.tau_le g.dag g.event (g.inbox a.author) x).trans
    ((Finset.card_le_card (Finset.filter_subset _ _)).trans hs)
  have who (x : Fin M) : x.val ≤ u := x.isLt.le.trans m
  cases a with
  | join x =>
    change Fits u [0,0,_,_]
    exact by simpa only [fits_cons,fits_nil,Nat.zero_le,true_and,and_true] using And.intro (remove x) (tau x)
  | update x =>
    change Fits u [0,1]
    simp [pos]
  | grant y x =>
    change Fits u [1,0,x.val,_,_,_]
    simp only [fits_cons,fits_nil]
    exact ⟨pos,Nat.zero_le _,who x,join x,remove x,remove y,trivial⟩
  | remove y x =>
    change Fits u [1,1,x.val]
    simp [pos,who]

theorem change_fits {n : ℕ} {c : Stage.Change} (legal : Legal n c) (le : 2*n ≤ u)
    (pos : 1 ≤ u) : Fits u (changes.put c) := by
  cases c with
  | keep => change Fits u [0,0]; simp
  | grow => change Fits u [0,1]; simp [pos]
  | replace v =>
    change Fits u [1,0,v]
    have l := (Finset.mem_Ico.mp legal).2.le.trans le
    simp [pos,l]
  | shrink v =>
    change Fits u [1,1,v]
    have l := (Finset.mem_Ico.mp legal).2.le.trans le
    simp [pos,l]

theorem address_seq {s : Ledger.State (Fin M)} (ok : Ledger.Valid s) {i : ℕ}
    (hi : i ∈ s.hist.seen) : (Head.LocalName.address s i).2 ≤ s.hist.seen.card+1 := by
  have got : s.index (Head.LocalName.address s i).1 (Head.LocalName.address s i).2 = some i :=
    (Head.LocalName.address_iff ok).mpr ⟨hi,rfl⟩
  cases h : s.owner with
  | none => simp [Ledger.State.index,h] at got
  | some x =>
    rw [Ledger.State.index,h,Option.bind_some] at got
    exact (History.index_bounds got).2.trans (s.hist.count_le x _)

theorem seen_limit (le : l ≤ Q) : (tr.base l).state.hist.seen.card ≤ l := by
  have r := (tr.sound l le).rank
  rw [(tr.sound l le).valid.reachable.rank_eq] at r
  rw [Nat.succ.inj r,Birth.issued]
  exact (List.length_filter_le ..).trans (List.length_take_le ..)

theorem papers_limit (l : ℕ) (y : Fin M) :
    2*(papers tr l y).length ≤ l ∧ Head.digits (papers tr l y) ≤ 2*l := by
  have length : (requests tr l).length ≤ l := by
    induction l with
    | zero => exact Nat.le_refl _
    | succ l ih =>
      rw [requests,List.length_append]
      split
      · rename_i h
        cases tr.cmd ⟨l,h⟩ <;> simp only [List.length_nil,List.length_cons] <;> omega
      simp only [List.length_nil]
      omega
  have charges (s : Ledger.State (Fin M)) (rs : List (Request (Fin M))) :
      Head.Trace.charges s y rs ≤ rs.length := by
    induction rs generalizing s with
    | nil => exact Nat.le_refl _
    | cons r rs ih =>
      have this : Head.Trace.charge s r y ≤ 1 := by
        unfold Head.Trace.charge
        cases Ledger.plan s r <;> simp [Head.concurrent]
        split_ifs <;> omega
      rw [Head.Trace.charges,List.length_cons]
      have := ih (Ledger.step s r)
      omega
  have bound := (charges (Ledger.init tr.anchor) _).trans length
  obtain ⟨_,_,count,volume,_⟩ := Head.Trace.per_station (token M) y tr.anchor (requests tr l)
  dsimp only [papers,Head.LocalName.publicFiles]
  omega

end BeeKEMVariants.Dynamic.D1Wire.Meta
