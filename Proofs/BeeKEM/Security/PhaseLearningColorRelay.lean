module

public import Proofs.BeeKEM.Security.PhaseLearningColorSpreadTable
public import Proofs.BeeKEM.Security.PhaseLearningManyRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Site Spread)
open HeldOut (Trace)
open Greedy (Serves)

variable {m q B W n k r : Nat} {F : Feature m q W} {v : Fin n → Trace m}

def records (F : Feature m q W) (v : Fin n → Trace m) : Labeling (Fin n) m q 1 :=
  F.data v (fun _ ↦ 0) (Common.all m)

def projected (F : Feature m q W) (v : Fin n → Trace m) (a b : Fin n) : Mask m q :=
  let S := records F v
  ⟨fun x ↦ S.reaches S.group b (.inl x),
   fun j ↦ S.reaches S.group b (S.site a (.inr j))⟩

def accepts (F : Feature m q W) (k : Nat) (v : Fin n → Trace m) (a b : Fin n) : Bool :=
  Scan.outsideWallet (projected F v a b) (v a).log k

theorem projected_iff (a b : Fin n) (c : Neighborhood.Coord m q) :
    Neighborhood.value (projected F v a b) c = true ↔
      (records F v).Spread (records F v).group b ((records F v).site a c) := by
  cases c with
  | inl x => exact (records F v).reaches_iff (records F v).group b (.inl x)
  | inr j =>
    exact (records F v).reaches_iff (records F v).group b ((records F v).site a (.inr j))

theorem accepts_iff (a b : Fin n) :
    accepts F k v a b = true ↔
      (records F v).AllowsFrom k (records F v).group a b := by
  rw [accepts,Scan.outsideWallet_iff,Labeling.wallet_iff_permitted]
  exact forall_congr' fun c ↦ imp_congr (projected_iff _ _ c) Iff.rfl

def edge (F : Feature m q W) (k : Nat) (v : Fin n → Trace m) (a b : Fin n) : Bool :=
  !(accepts F k v a b && accepts F k v b a)

theorem edge_symm (F : Feature m q W) (k : Nat) (v : Fin n → Trace m) (a b : Fin n) :
    edge F k v a b = edge F k v b a := by rw [edge,edge,Bool.and_comm]

theorem edge_false (a b : Fin n) :
    edge F k v a b = false ↔ accepts F k v a b = true ∧ accepts F k v b a = true := by
  rw [edge,Bool.not_eq_false',Bool.and_eq_true]

theorem lift {c : Fin n → Fin B} {b : Fin n} {y : Site m q}
    (h : (F.data v c (Common.all m)).Spread c b y) :
    (records F v).Spread (records F v).group b y := by
  induction h with
  | target j hit => exact .target j hit
  | leaf a _ i x _ e ih => exact .leaf (S := records F v) (part := (records F v).group) (b := b) a rfl i x ih e
  | row a _ i j _ e ih => exact .row (S := records F v) (part := (records F v).group) (b := b) a rfl i j ih e

theorem fits_of_proper {c : Fin n → Fin B}
    (ok : ∀ a b, edge F k v a b = true → c a ≠ c b) : Greedy.Fits F k v c := by
  apply Labeling.clear_iff_allows.mpr
  intro a b same x due
  have pass : edge F k v a b = false := Bool.eq_false_iff.mpr fun e ↦ ok a b e same.symm
  exact (accepts_iff _ _).mp ((edge_false a b).mp pass).1 x (lift due)

def rule (F : Feature m q W) : Many.Rule m q W :=
  ⟨F,fun k _ y ↦ edge F k y⟩

theorem task (color : ∃ c : Fin n → Fin (r+1), ∀ a b, edge F k v a b = true → c a ≠ c b) :
    Many.Task (rule F) k r v :=
  ⟨edge_symm F k v,color,fun _ _ ↦ fits_of_proper⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Relay
