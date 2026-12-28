module

public import Proofs.BeeKEM.Security.PhaseLearningTeachFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open HeldOut (Trace)
open Neighborhood (merge)

variable {n w Q m q B W : Nat}
variable (k : Nat) (C : Plan m q B W) (R : Seed n w Q → Trace m)
    (keys : KeysUsed m q B W) (I : Finset (Seed n w Q))

def supplies (x v : Trace m) (i : Fin B) : Bool :=
  ((List.finRange (m+1)).all fun u ↦ !(least q v).initial u ||
    (decide ((i,Sum.inl u) ∈ keys) && C.mark x i (.inl u))) &&
  ((List.finRange (q+1)).all fun s ↦ !(least q v).row s ||
    (decide ((i,C.field.row v s) ∈ keys) && C.mark x i (C.field.row v s)))

theorem supplies_iff (x v : Trace m) (i : Fin B) :
    supplies C keys x v i = true ↔ C.Supplies keys x v i := by
  have imp (a b : Bool) : ((!a) || b) = true ↔ (a = true → b = true) := by cases a <;> simp
  simp only [supplies,Plan.Supplies,Plan.request,Plan.report,Bool.and_eq_true,
    List.all_eq_true,List.mem_finRange,true_implies,imp,decide_eq_true_eq]

def pair (j : Seed n w Q) (i : Fin B) : Bool :=
  (List.finRange (w * 2^(n*Q))).all fun u ↦ !(decide (u ∈ I)) ||
    fits (Common.all m) k (R j) (merge (least q (R j)) (C.project (R j) (R u) i))

theorem pair_iff (j : Seed n w Q) (i : Fin B) :
    pair k C R I j i = true ↔ C.Compatible (R j) i (R '' I) k := by
  have imp (a b : Bool) : ((!a) || b) = true ↔ (a = true → b = true) := by cases a <;> simp
  simp only [pair,Plan.Compatible,Set.forall_mem_image,Finset.mem_coe,List.all_eq_true,
    List.mem_finRange,true_implies,imp,decide_eq_true_eq,Common.fits_iff]

def check : Bool :=
  (List.finRange (w * 2^(n*Q))).all fun i ↦ !(decide (i ∈ I)) ||
    (List.finRange (w * 2^(n*Q))).all fun j ↦
      !(decide ((ticket n w Q i).1 = (ticket n w Q j).1)) ||
        (!verdict k (R j) || (List.finRange B).any fun a ↦
          supplies C keys (R i) (R j) a && pair k C R I j a)

theorem check_iff : check k C R keys I = true ↔ Checked k C R keys I := by
  have imp (a b : Bool) : ((!a) || b) = true ↔ (a = true → b = true) := by cases a <;> simp
  have win (v : Trace m) : verdict k v = true ↔ Game.Accept k true v := by
    simp only [verdict,Game.Accept,Bool.and_eq_true,Cost.check_iff]
  simp only [check,Checked,Plan.Transfers,Finset.mem_coe,
    List.all_eq_true,List.any_eq_true,List.mem_finRange,true_implies,true_and,imp,
    decide_eq_true_eq,win,Bool.and_eq_true,supplies_iff,pair_iff]

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach
