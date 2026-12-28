module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofPlace

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open Select.Meter.Log (records extract extract_value extract_steps extractBound fits)
open AncestorCheck (stageFee stage_step measureAge_value measureAge_steps ageFee age_le searchFee)
open WalletGap (search none_iff found search_steps)

def locate (M : Profile m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Tick (Token m q) :=
  let res := WalletGap.search M k t
  let cost := (m+1)+(q+1)*4+res.steps
  match res.value with
  | none => ⟨(none,0,0,0,0),cost+6⟩
  | some a =>
    let r := extract t.log
    let out := AncestorCheck.pack r.value t.dag i a
    ⟨out.value,cost+r.steps+out.steps+2⟩

def Hit (M : Profile m q) (k : Nat) (i : Slot q) (t : Transcript (User m)) (b : Token m q) :=
  ∃ s, (Scan.leaks t.log)[b.2.1.val]? = some (b.2.2.1,s) ∧
    clash M t k b.2.2.1 s b.1 ∧ age t b.2.2.1 s b.1 = b.2.2.2.1.val ∧
    AncestorCheck.Step k i t b.2.2.1 s b.2.2.2.2

theorem located_before {w : Nat} (le : w ≤ k) (log : Timing.EntryLog t.dag t.log) (len : t.log.length ≤ q+1)
    (hit : Screen.Accept k i.val t) (blocked : ¬ M.leaves.OutsideWallet t.log w) :
    Hit M k i t (locate M w i t).value ∧ (locate M w i t).value.2.2.2.1.val < w := by
  cases yes : (WalletGap.search M w t).value with
  | none => exact (blocked (none_iff.mp yes)).elim
  | some a =>
    obtain ⟨get,bad⟩ := found yes
    have bound := (show (Scan.leaks t.log).length ≤ q+1 from
      (List.length_filterMap_le _ _).trans len)
    have small : a.1.2 ≤ q := Nat.le_of_lt_succ
      ((List.getElem?_eq_some_iff.mp get).choose.trans_le bound)
    have leak := Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨a.1.2,get⟩)
    have why := stage_step log hit leak
    have cap := (age_le t a.1.1.1 a.1.1.2 a.2).trans len
    simp only [locate,yes,extract_value,AncestorCheck.pack,measureAge_value,min_eq_left small,
      min_eq_left cap,Hit]
    exact ⟨⟨a.1.1.2,get,⟨bad.1,bad.2.trans_le le⟩,rfl,why⟩,bad.2⟩

theorem located (log : Timing.EntryLog t.dag t.log) (len : t.log.length ≤ q+1)
    (hit : Screen.Accept k i.val t) (blocked : ¬ M.leaves.OutsideWallet t.log k) :
    Hit M k i t (locate M k i t).value :=
  (located_before le_rfl log len hit blocked).1

theorem locate_steps (M : Profile m q) (k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (locate M k i t).steps ≤ WalletGap.fee m q := by
  have low := Nat.add_le_add_left (search_steps M k len views)
    ((m+1)+(q+1)*4)
  cases yes : (WalletGap.search M k t).value with
  | none =>
    simp only [locate,yes]
    unfold WalletGap.fee
    omega
  | some a =>
    have ok := fits len views
    have mem : a.1.1 ∈ (records t.log).leaks :=
      List.mem_iff_getElem?.mpr ⟨_,(found yes).1⟩
    have paid : (AncestorCheck.pack (records t.log) t.dag i a).steps ≤ ageFee (q+1) + stageFee (q+1) + 12 :=
      Nat.add_le_add_right (Nat.add_le_add (measureAge_steps ok _ (ok.view _ mem) _)
        (AncestorCheck.stage_steps ok _ _ _ _)) _
    simp only [locate,yes,extract_value]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add low (extract_steps len)) paid)
      (by decide : 2 ≤ 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
