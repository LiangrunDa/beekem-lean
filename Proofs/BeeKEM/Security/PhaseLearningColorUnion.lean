module

public import Proofs.BeeKEM.Security.PhaseLearningColorBridge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {m q B n : Nat} (S : Labeling (Fin n) m q B)

def unionTable : Online m q B :=
  let need := Vector.ofFn S.need
  { initial := fun i x ↦ (List.finRange n).any fun a ↦
      decide (S.group a = i) && need[a.val].initial x
    read := fun i j xs ↦ (List.finRange n).any fun a ↦
      decide (S.group a = i) && sameLog (S.view a j) xs && need[a.val].row j }

theorem union_initial (i : Fin B) (x : User m) :
    S.unionTable.initial i x = true ↔ S.HasLeaf i x := by
  simp only [unionTable,Vector.getElem_ofFn,Fin.eta,List.any_eq_true,List.mem_finRange,
    true_and,Bool.and_eq_true,decide_eq_true_eq,HasLeaf]

theorem union_row (i : Fin B) (s : Slot q) (xs : List (Query (User m))) :
    S.unionTable.read i s xs = true ↔ S.HasRow i s xs := by
  simp only [unionTable,Vector.getElem_ofFn,Fin.eta,List.any_eq_true,List.mem_finRange,
    true_and,Bool.and_eq_true,decide_eq_true_eq,sameLog_iff,and_assoc,HasRow]

theorem union_target (a : Fin n) (s : Slot q) (on : Targets S.use (S.trace a).log s) :
    (S.chosen S.unionTable a).row s = true :=
  (S.union_row _ _ _).mpr ⟨a,rfl,rfl,Common.least_target on⟩

theorem union_closed_iff : S.Closed S.unionTable ↔ S.Bridged := by
  constructor
  · intro closed a b same s yes view
    have hit := (S.union_row _ _ _).mpr ⟨b,same,view,yes⟩
    obtain ⟨leaf,row⟩ := (closed a).2 s hit
    exact ⟨fun x e ↦ (S.union_initial _ x).mp (leaf x e),
      fun j e ↦ (S.union_row _ j _).mp (row j e)⟩
  intro ok a
  refine ⟨S.union_target a,?_⟩
  intro s mark
  obtain ⟨b,same,view,on⟩ := (S.union_row _ s _).mp mark
  obtain ⟨leaf,row⟩ := ok a b same s on view
  exact ⟨fun x e ↦ (S.union_initial _ _).mpr (leaf x e),
    fun j e ↦ (S.union_row _ _ _).mpr (row j e)⟩

theorem union_eq_iff : S.unionTable = S.train.online ↔ S.Bridged := by
  rw [S.train_eq]
  constructor
  · intro eq
    apply S.union_closed_iff.mp
    rw [eq]
    exact S.closed_smallest
  intro ok
  refine congrArg₂ Online.mk (funext fun i ↦ funext fun x ↦ ?_)
    (funext fun i ↦ funext fun s ↦ funext fun xs ↦ ?_)
  · change S.unionTable.initial i x = S.smallest.initial i x
    rw [Bool.eq_iff_iff,S.union_initial,S.initial_iff,ok.initial_iff]
  change S.unionTable.read i s xs = S.smallest.read i s xs
  rw [Bool.eq_iff_iff,S.union_row,S.read_iff,ok.demand_iff]

def bridgeCheck : Bool :=
  let D := S.unionTable
  (List.finRange n).all fun a ↦ Scan.rostered (S.chosen D a) (S.trace a).dag (S.trace a).log

theorem bridgeCheck_iff : S.bridgeCheck = true ↔ S.Bridged := by
  rw [← S.union_closed_iff]
  simp only [bridgeCheck,List.all_eq_true,List.mem_finRange,true_implies,Scan.rostered_iff]
  exact ⟨fun ok a ↦ ⟨S.union_target a,ok a⟩,fun h a ↦ (h a).2⟩

theorem union_iff (k : Nat) :
    S.Covers S.unionTable k ↔ S.bridgeCheck = true ∧ S.WalletPairs k := by
  rw [S.bridgeCheck_iff]
  constructor
  · exact fun h ↦ ⟨S.union_closed_iff.mp h.closed,h.wallets⟩
  rintro ⟨ok,pairs⟩
  rw [S.union_eq_iff.mpr ok,S.train_eq]
  exact (ok.clear_iff.mpr pairs).covers

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
