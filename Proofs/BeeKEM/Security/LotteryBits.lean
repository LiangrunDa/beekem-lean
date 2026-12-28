module

public import Proofs.BeeKEM.Security.LotteryCostSeed
public import Proofs.BeeKEM.Security.LotteryWallet
public import Proofs.BeeKEM.Security.CoverRows

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

open Neighborhood (Coord value)

def size (m q d : Nat) := 2 ^ (m+1+(q+1)+d)

def copies (m q : Nat) := 2 ^ (m+1+(q+1))

theorem positive (m q : Nat) : 0 < copies m q := by unfold copies; positivity

theorem factor (m q d : Nat) : size m q d = copies m q * 2 ^ d := by
  exact pow_add _ _ _

theorem count (s : Finset (Coord m q)) (v : CoveringArray.Row (Coord m q)) (small : s.card ≤ d) :
    (Finset.univ.filter fun r ↦ CoveringArray.hit s v (seedEquiv m q d r)).card = copies m q := by
  let f := fun a : CoveringArray.Seed (Coord m q) d ↦ if CoveringArray.hit s v a then 1 else 0
  have eq := Equiv.sum_comp (seedEquiv m q d) f
  simp only [f, Finset.sum_boole, Nat.cast_id] at eq
  rw [eq, CoveringArray.hit_count s v small]
  simp [Coord, User, Slot, copies]

abbrev Spots (m q : Nat) := Slot q → Transcript (User m) → Finset (Coord m q)
abbrev Pattern (m q : Nat) := Slot q → Transcript (User m) → Mask m q

variable (d k : Nat) (ok : Residual.Rule m) (spots : Spots m q) (pattern : Pattern m q)
    (few : ∀ i t, Screen.Accept k i.val t → ok t = true → (spots i t).card ≤ d)

def sample : Design m q k (size m q d) (copies m q) where
  ok := ok
  choose i t r := CoveringArray.hit (spots i t) (value (pattern i t)) (seedEquiv m q d r)
  mask i r := Cover.mask i (fun a ↦ seedEquiv m q d r (.inl a))
  active _ _ := by simp [Cover.mask]
  count i t sc yes := count _ _ (few i t sc yes)

theorem selected {i : Slot q} {r : Fin (size m q d)} {t : Transcript (User m)}
    (yes : (sample d k ok spots pattern few).choose i t r = true) :
    CoveringArray.Agrees (spots i t) (value (pattern i t))
      (fun a ↦ seedEquiv m q d r (.inl a)) :=
  CoveringArray.agrees_of_hit yes

def sparse (d k : Nat) (spots : Spots m q) (t : Transcript (User m)) : Bool :=
  (List.finRange (q+1)).all fun i ↦ !Screen.judge k i.val t || decide ((spots i t).card ≤ d)

theorem sparse_iff (t : Transcript (User m)) :
    sparse d k spots t = true ↔ ∀ i, Screen.Accept k i.val t → (spots i t).card ≤ d := by
  simp only [sparse, List.all_eq_true, List.mem_finRange, forall_true_left,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, ← Screen.judge_iff]
  apply forall_congr'
  intro i
  cases Screen.judge k i.val t <;> simp

def draw (d k : Nat) (ok : Residual.Rule m) (spots : Spots m q) (pattern : Pattern m q) :
    Design m q k (size m q d) (copies m q) :=
  sample d k (fun t ↦ ok t && sparse d k spots t) spots pattern
    (fun i t sc yes ↦ (sparse_iff d k spots t).mp (Bool.and_eq_true _ _ |>.mp yes).2 i sc)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
