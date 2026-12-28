module

public import Proofs.BeeKEM.Security.CommonPackLabelBasis

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α : Type} {m q B W n : Nat} {S : Labeling α m q B}

abbrev Words (m q B W : Nat) := Fin B → Slot q → Fin W → List (Query (User m))

def Listed (S : Labeling α m q B) (book : Words m q B W) : Prop :=
  ∀ i s xs, S.Demand i s xs → ∃ w, book i s w = xs

def countBound (m q B W : Nat) := B*(m+1)*(q+3) + B*((q+1)*W)*(q+2)

abbrev Index (m q B W : Nat) := Fin B × User m ⊕ Fin B × Slot q × Fin W

def locations (book : Words m q B W) : Index m q B W → Location m q B
  | .inl (i,u) => .initial i u
  | .inr (i,s,w) => .row i s (book i s w)

variable {book : Words m q B W}

theorem Listed.complete (ok : S.Listed book) (l : Location m q B) (must : S.Marked l) :
    ∃ b, locations book b = l := by
  cases l with
  | initial i u => exact ⟨.inl (i,u),rfl⟩
  | row i s xs =>
    obtain ⟨w,rfl⟩ := ok i s xs must
    exact ⟨.inr (i,s,w),rfl⟩

theorem chain_total (book : Words m q B W) :
    ∑ b, ((locations book b).chain+1) ≤ countBound m q B W := by
  rw [Fintype.sum_sum_type, countBound]
  apply Nat.add_le_add
  · simp [locations,Location.chain,User]
  calc
    _ ≤ ∑ _b : Fin B × Slot q × Fin W, (q+2) := by
      refine Finset.sum_le_sum fun ⟨i,s,w⟩ _ ↦ ?_
      exact Nat.add_le_add_right (Nat.sub_le _ _) 1
    _ = _ := by simp [Slot]

theorem Listed.representatives (ok : S.Listed book) :
    ∃ n ≤ countBound m q B W, ∃ f : Fin n → α, Function.Injective f ∧ S.Represents f := by
  obtain ⟨n,bound,f,inj,rep⟩ := S.basis (locations book) ok.complete
  exact ⟨n,bound.trans (chain_total book),f,inj,rep⟩

def Cache.trim (C : Cache m q B) (book : Words m q B W) : Cache m q B where
  initial := C.initial
  words := Vector.ofFn fun s ↦ Vector.ofFn fun i ↦
    ((List.finRange W).map (book i s)).filter (C.online.read i s)

theorem Cache.trim_le (C : Cache m q B) (book : Words m q B W) (s : Slot q) (i : Fin B) :
    (C.trim book).words[s.val][i.val].length ≤ W := by
  simp only [trim,Vector.getElem_ofFn]
  exact (List.length_filter_le ..).trans (by simp)

theorem Cache.read_iff_mem (C : Cache m q B) (i : Fin B) (s : Slot q)
    (xs : List (Query (User m))) :
    C.online.read i s xs = true ↔ xs ∈ C.words[s.val][i.val] := by
  simp only [Cache.online,List.any_eq_true,sameLog_iff]
  exact ⟨fun ⟨_,mem,e⟩ ↦ e.symm ▸ mem,fun mem ↦ ⟨xs,mem,rfl⟩⟩

theorem Cache.trim_read (C : Cache m q B) (book : Words m q B W)
    (i : Fin B) (s : Slot q) (xs : List (Query (User m))) :
    (C.trim book).online.read i s xs = true ↔ (∃ w, book i s w = xs) ∧
      C.online.read i s xs = true := by
  rw [read_iff_mem]
  simp only [trim,Vector.getElem_ofFn,Fin.eta,List.mem_filter,List.mem_map,
    List.mem_finRange,true_and]

def reduced (S : Labeling α m q B) (f : Fin n → α) (book : Words m q B W) : Cache m q B :=
  (S.sample f).train.trim book

theorem Listed.online {f : Fin n → α} (ok : S.Listed book) (rep : S.Represents f) :
    (S.reduced f book).online = S.smallest := by
  have base : (S.sample f).train.online = S.smallest := (train_eq _).trans rep.smallest
  suffices ((S.sample f).train.trim book).online.read = S.smallest.read from
    congrArg₂ Online.mk (congrArg Online.initial base) this
  funext i s xs
  rw [Bool.eq_iff_iff,Cache.trim_read,base,read_iff]
  exact ⟨And.right,fun bit ↦ ⟨ok i s xs bit,bit⟩⟩

theorem Listed.covers {f : Fin n → α} {k : Nat} (ok : S.Listed book) (rep : S.Represents f)
    (checked : (S.sample f).check k = true) : S.Covers (S.reduced f book).online k := by
  rw [ok.online rep]
  exact (rep.clear.mp (((S.sample f).check_iff k).mp checked)).covers

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
