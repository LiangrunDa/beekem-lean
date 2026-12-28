module

public import Proofs.BeeKEMVariants.D1.Stream.Allocation
public import Proofs.BeeKEMVariants.D1.Wire.WireHead

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M i n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def surcharge (group : Word) (tags : Tags M) : Head.Archive (Fin M) Unit → ℕ
  | [] => 0
  | p :: ps => max (contextBits group (tags p.signer p.seq)) (surcharge group tags ps)

theorem surcharge_max {p : Head.Note (Fin M) Unit} {ps : Head.Archive (Fin M) Unit}
    (group : Word) (tags : Tags M) (mem : p ∈ ps) :
    contextBits group (tags p.signer p.seq) ≤ surcharge group tags ps := by
  induction ps with
  | nil => contradiction
  | cons h ps ih =>
    rw [surcharge]
    rcases List.mem_cons.mp mem with rfl | hit
    · exact le_max_left ..
    exact (ih hit).trans (le_max_right ..)

open scoped Classical in
def fee (n : ℕ) (group : Word) (tags : Tags M) (p : Head.Note (Fin M) Unit) :=
  if p ∈ allPapers tr n then
    (encode tr.anchor (letter (tr.base n).state group tags p)).length
  else 0

def ceiling (n : ℕ) (group : Word) (tags : Tags M) :=
  surcharge group tags (allPapers tr n) + 17*width (maxAux M n)

theorem fee_le (le : n ≤ Q) (group : Word) (tags : Tags M)
    (p : Head.Note (Fin M) Unit) (short : p.body.length ≤ 4) :
    fee tr n group tags p ≤ ceiling tr n group tags := by
  unfold fee
  split
  · rename_i mem
    have high := surcharge_max group tags mem
    obtain ⟨y,_,hit⟩ := List.mem_flatMap.mp mem
    have small := aux_upper tr le hit group (tags p.signer p.seq)
    exact (bound_attach _ _ _ _ _).trans (Nat.add_le_add high (Nat.mul_le_mul (by omega) small))
  exact Nat.zero_le _

theorem fee_actual (n : ℕ) (group : Word) (tags : Tags M) :
    Head.Fan.cost (fee tr n group tags) (allPapers tr n) =
      billed (tr.base n).state tr.anchor group tags (allPapers tr n) := by
  unfold Head.Fan.cost billed
  congr 1
  exact List.map_congr_left fun p hit ↦ ite_eq_left hit

theorem flatten_cost (f : Head.Note (Fin M) Unit → ℕ) (n : ℕ) :
    Head.Fan.cost f (allPapers tr n) = ∑ y, Head.Fan.cost f (papers tr n y) := by
  have eq (xs : List (Fin M)) : Head.Fan.cost f (xs.flatMap (papers tr n)) =
      (xs.map fun y ↦ Head.Fan.cost f (papers tr n y)).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons,Head.Fan.cost,List.map_append,List.sum_append,
        List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
  rw [allPapers,eq,← List.sum_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset]

def incident (n : ℕ) (group : Word) (tags : Tags M) (i : ℕ) :=
  Head.Fan.total (fee tr n group tags) (token M) tr.anchor i (requests tr n)

theorem invoice (le : n ≤ Q) (group : Word) (tags : Tags M) :
    billed (tr.base n).state tr.anchor group tags (allPapers tr n) =
      ∑ i ∈ (tr.base n).state.hist.seen, incident tr n group tags i := by
  rw [← fee_actual,flatten_cost]
  exact (Head.Fan.total_cost _ _ _ _ _ (by rw [requests_run tr n le])).symm

end BeeKEMVariants.Dynamic.D1Wire.Meta
end
