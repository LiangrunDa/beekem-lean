module

public import Proofs.BeeKEM.Security.CommonPackLabelTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {N m q B : Nat}

structure Cache (m q B : Nat) where
  initial : Vector (Vector Bool (m+1)) B
  words : Vector (Vector (List (List (Query (User m)))) B) (q+1)

def Cache.online (C : Cache m q B) : Online m q B where
  initial i u := C.initial[i.val][u.val]
  read i s xs := C.words[s.val][i.val].any (sameLog xs)

variable (S : Labeling (Fin N) m q B)

def starts (prev : Cells N q) (i : Fin B) (u : User m) : Bool :=
  (List.finRange N).any fun a ↦ decide (S.group a = i) &&
    (List.finRange (q+1)).any fun j ↦ prev[a.val][j.val] &&
      Scan.rosterLeaf (S.trace a).dag (S.trace a).log j u

def words (prev : Cells N q) (s : Slot q) (i : Fin B) : List (List (Query (User m))) :=
  ((List.finRange N).filter fun a ↦ decide (S.group a = i) && prev[a.val][s.val]).map
    fun a ↦ S.view a s

def train : Cache m q B :=
  let done := S.table (q+1)
  ⟨Vector.ofFn fun i ↦ Vector.ofFn (S.starts done i),
    Vector.ofFn fun s ↦ Vector.ofFn (S.words done s)⟩

theorem starts_iff (i : Fin B) (u : User m) :
    S.train.online.initial i u = true ↔ S.Initial i u := by
  simp only [train, Cache.online, Vector.getElem_ofFn, starts, List.any_eq_true,
    List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq, table_full,
    Scan.rosterLeaf_iff, Initial]

theorem mem_words (s : Slot q) (i : Fin B) (xs : List (Query (User m))) :
    xs ∈ S.train.words[s.val][i.val] ↔ S.Demand i s xs := by
  simp only [train, Vector.getElem_ofFn, Fin.eta, words, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, Bool.and_eq_true, decide_eq_true_eq, table_full]
  constructor
  · rintro ⟨a,⟨rfl,must⟩,rfl⟩
    exact must
  intro must
  obtain ⟨a,rfl,rfl,_⟩ := (S.demand_iff _ _ _).mp must
  exact ⟨a,⟨rfl,must⟩,rfl⟩

theorem reads_iff (i : Fin B) (s : Slot q) (xs : List (Query (User m))) :
    S.train.online.read i s xs = true ↔ S.Demand i s xs := by
  simp only [Cache.online, List.any_eq_true, sameLog_iff, mem_words]
  exact ⟨fun ⟨_,must,e⟩ ↦ e.symm ▸ must,fun must ↦ ⟨xs,must,rfl⟩⟩

theorem train_eq : S.train.online = S.smallest := by
  suffices S.train.online.initial = S.smallest.initial ∧ S.train.online.read = S.smallest.read by
    exact congrArg₂ Online.mk this.1 this.2
  constructor
  · funext i u
    rw [Bool.eq_iff_iff,starts_iff,initial_iff]
  funext i s xs
  rw [Bool.eq_iff_iff,reads_iff,read_iff]

theorem words_le (s : Slot q) (i : Fin B) : S.train.words[s.val][i.val].length ≤ N := by
  simp only [train,Vector.getElem_ofFn,words,List.length_map]
  exact (List.length_filter_le ..).trans (by simp)

def check (k : Nat) : Bool :=
  let D := S.train.online
  (List.finRange N).all fun a ↦ Scan.outsideWallet (S.chosen D a) (S.trace a).log k

theorem check_iff (k : Nat) : S.check k = true ↔ S.Clear k := by
  simp only [check,train_eq,List.all_eq_true,List.mem_finRange,true_implies,
    Scan.outsideWallet_iff,Clear]

theorem trained_iff (k : Nat) : S.Covers S.train.online k ↔ ∃ D, S.Covers D k := by
  rw [train_eq,← clear_iff]
  exact ⟨Covers.clear,Clear.covers⟩

theorem trained (k : Nat) (pos : 0 < B) (ok : S.check k = true) (a : Fin N) :
    ((S.train.online.planWith S.cut).earliest pos k S.use).ok (S.trace a) = true := by
  rw [train_eq]
  exact ((S.check_iff k).mp ok).covers.admitted pos a

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
