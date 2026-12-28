module

public import Proofs.BeeKEM.Security.PhaseLearningColorSpread

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α β : Type} {m q B n : Nat} {S : Labeling α m q B} {part : α → β} {b : α}

theorem spread_row_iff (s : Slot q) (xs : List (Query (User m))) :
    S.Spread part b (.inr (s,xs)) ↔
      (S.view b s = xs ∧ Targets S.use (S.trace b).log s) ∨
        ∃ a, part a = part b ∧ S.view a s = xs ∧
          ∃ i, S.Spread part b (S.site a (.inr i)) ∧
            RosterRow (S.trace a).dag (S.trace a).log i s := by
  constructor
  · intro h
    generalize eq : (Sum.inr (s,xs) : Site m q) = t at h
    cases h with
    | target j hit =>
      obtain ⟨rfl,view⟩ := Prod.mk.inj (Sum.inr.inj eq)
      exact .inl ⟨view.symm,hit⟩
    | row a same i j prev edge =>
      obtain ⟨rfl,view⟩ := Prod.mk.inj (Sum.inr.inj eq)
      exact .inr ⟨a,same,view.symm,i,prev,edge⟩
    | leaf => contradiction
  rintro (⟨rfl,hit⟩|⟨a,same,rfl,i,prev,edge⟩)
  · exact .target s hit
  exact .row a same i s prev edge

theorem spread_leaf_iff (x : User m) :
    S.Spread part b (.inl x) ↔
      ∃ a, part a = part b ∧ ∃ i, S.Spread part b (S.site a (.inr i)) ∧
        RosterInitial (S.trace a).dag (S.trace a).log i x := by
  constructor
  · intro h
    generalize eq : (Sum.inl x : Site m q) = t at h
    cases h with
    | target | row => contradiction
    | leaf a same i y prev edge =>
      obtain rfl := Sum.inl.inj eq
      exact ⟨a,same,i,prev,edge⟩
  rintro ⟨a,same,i,prev,edge⟩
  exact .leaf a same i x prev edge

variable (S : Labeling (Fin n) m q B) [DecidableEq β] (part : Fin n → β) (b : Fin n)

def prior (prev : Cells n q) (s : Slot q) (xs : List (Query (User m))) : Bool :=
  (sameLog (S.view b s) xs && target S.use (S.trace b).log s) ||
  (List.finRange n).any fun a ↦ decide (part a = part b) && sameLog (S.view a s) xs &&
    (List.finRange (q+1)).any fun i ↦ prev[a.val][i.val] &&
      Scan.rosterRow (S.trace a).dag (S.trace a).log i s

theorem prior_iff (prev : Cells n q) (s : Slot q) (xs : List (Query (User m))) :
    S.prior part b prev s xs = true ↔
      (S.view b s = xs ∧ Targets S.use (S.trace b).log s) ∨
        ∃ a, part a = part b ∧ S.view a s = xs ∧
          ∃ i : Slot q, prev[a.val][i.val] = true ∧
            RosterRow (S.trace a).dag (S.trace a).log i s := by
  simp only [prior,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,sameLog_iff,target_iff,Scan.rosterRow_iff,and_assoc]

def spreadTable : Nat → Cells n q
  | 0 => Vector.replicate n (Vector.replicate (q+1) false)
  | d+1 => let prev := spreadTable d
           Vector.ofFn fun a ↦ Vector.ofFn fun s ↦ S.prior part b prev s (S.view a s)

theorem spreadTable_iff (d : Nat) (a : Fin n) (s : Slot q) (enough : q+1 ≤ d+s.val) :
    (S.spreadTable part b d)[a.val][s.val] = true ↔ S.Spread part b (S.site a (.inr s)) := by
  induction d generalizing a s with
  | zero => have := s.isLt; omega
  | succ d ih =>
    rw [spreadTable,Vector.getElem_ofFn,Vector.getElem_ofFn,prior_iff]
    refine Iff.trans ?_ (spread_row_iff s (S.view a s)).symm
    refine or_congr Iff.rfl (exists_congr fun y ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ exists_congr fun i ↦ and_congr_left fun edge ↦ ?_)
    have lt : s.val < i.val := edge.lt
    exact ih y i (by omega)

def reaches (y : Site m q) :=
  let prev := S.spreadTable part b (q+1)
  match y with
  | .inr (s,xs) => S.prior part b prev s xs
  | .inl x => (List.finRange n).any fun a ↦ decide (part a = part b) &&
      (List.finRange (q+1)).any fun i ↦ prev[a.val][i.val] &&
        Scan.rosterLeaf (S.trace a).dag (S.trace a).log i x

theorem reaches_iff (y : Site m q) :
    S.reaches part b y = true ↔ S.Spread part b y := by
  have full := fun a s ↦ S.spreadTable_iff part b (q+1) a s (Nat.le_add_right _ _)
  rcases y with x | ⟨s,xs⟩
  · simp only [reaches,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
      decide_eq_true_eq,Scan.rosterLeaf_iff,full,spread_leaf_iff]
  simp only [reaches,prior_iff,full,spread_row_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
