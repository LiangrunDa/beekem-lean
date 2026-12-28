module

public import Proofs.BeeKEMVariants.D1.Machine.TransitFeeAmounts

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Fee
open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {B : ℕ → Type} {V : Side.Family P bits m r B}
    {k : ℕ} {w : ℕ → Bool} {u : Bits (r z)} {clock : Side.Clock bits q z}
    {J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)}

variable {tag : Labels}

variable {n l : ℕ}

def store (xs : List Word) := xs.map frame

def lookup (xs : List Word) (j : ℕ) := (store xs).getD j []

theorem store_time {T : Type} {e : T ↪ Word} {xs : T → List Word}
    (h : ComputableInPolyTime xs e (encList encBits)) :
    ComputableInPolyTime (fun t ↦ store (xs t)) e (encList encBits) :=
  mapWith (left_time (left_time (ComputableInPolyTime.snd e encBits))) id' h

theorem lookup_time {T : Type} {e : T ↪ Word} {xs : T → List Word} {j : T → ℕ}
    (h : ComputableInPolyTime xs e (encList encBits)) (a : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun t ↦ lookup (xs t) (j t)) e encBits :=
  listGetDWithInput (store_time h) a []

theorem snapshot
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (extra : Fin (q z+1) → Request (Fin (m z+1)) → Word)
    (le : n ≤ q z+1)
    (active : ∀ j : Fin (q z+1), j.val < n → ∃ req, tr.cmd j = .inr req) :
    store (replies tr.cmd extra n) = ((List.finRange (q z+1)).take n).map
      (fun j ↦ Bill.outgoing tr j (fun r ↦ frame (extra j r))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let j : Fin (q z+1) := ⟨n,le⟩
    obtain ⟨r,cmd⟩ := active j (Nat.lt_succ_self n)
    have old := ih (Nat.le_of_succ_le le) (fun b lt ↦ active b (lt.trans (Nat.lt_succ_self _)))
    unfold store replies at old ⊢
    rw [Routing.priorCalls,dite_eq_left (show n < q z+1 from le)]
    dsimp only [j] at cmd
    rw [List.take_succ_eq_append_getElem (by simpa using (show n < q z+1 from le)),
      List.getElem_finRange]
    simp only [cmd,List.map_append,List.map_nil,List.map_cons,old]
    apply congrArg (_ ++ ·)
    change [frame (extra ⟨n,le⟩ r)] = [Bill.outgoing tr ⟨n,le⟩ (fun r ↦ frame (extra ⟨n,le⟩ r))]
    rw [Bill.outgoing,cmd]

theorem fetch_slot {f : Fin Q → Word} {j : ℕ} (le : n ≤ Q) :
    ((((List.finRange Q).take n).map f).getD j []) =
      if h : j < n then f ⟨j,h.trans_le le⟩ else [] := by
  rw [List.getD_eq_getElem?_getD]
  by_cases lt : j < n
  · have mem : j < (((List.finRange Q).take n).map f).length := by simp [Nat.min_eq_left le,lt]
    rw [dite_eq_left lt,List.getElem?_eq_getElem mem,List.getElem_map,List.getElem_take,
      List.getElem_finRange]
    rfl
  rw [dite_eq_right lt,List.getElem?_eq_none (by simpa [Nat.min_eq_left le] using Nat.le_of_not_lt lt)]
  rfl

end Fee
end BeeKEMVariants.Dynamic.D1Transit
