module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNative

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

open Storage.Many (Follows)
open OperationTrace (Same)
open Adaptive (Policy)

namespace Native

variable (D : Fin N → Mask m q) (hh : 0 < h) (k : Nat) (t : Transcript (User m))

def inspect (i : Slot q) : Tick Bool :=
  let mark := t.log.any (Screen.challengeAt (i.val+1)) && t.log.any (Screen.updateAt (i.val+1))
  let L := BoundedProfile.least h i t
  let found := Fold.find hh k i t D
  ⟨!mark || (!L.value.isSome || found.value.isSome),
    scanBound t.log.length 16 + L.steps + found.steps + 8⟩

theorem inspected (i : Slot q) :
    (inspect D hh k t i).value = true ↔
      Screen.Marked i.val t → present h i t → ∃ a, Covers (D a) hh k i t := by
  simp only [inspect,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Screen.marked_iff,
    ← imp_iff_not_or]
  exact forall_congr' fun _ ↦ forall_congr' fun yes ↦ search D hh yes

def check : Tick Bool := Cost.every (List.finRange (q+1)) (inspect D hh k t)

theorem checked (B : Fin N → Policy m q) :
    (check (Adaptive.tableAt B t) hh k t).value = true ↔ All B hh k t := by
  simp only [check,Cost.every_true,List.mem_finRange,forall_const,inspected,Adaptive.tableAt,All]

def fee (m q h N : Nat) :=
  scanBound (q+1) (scanBound (q+1) 16 + BoundedProfile.fee m q h + Fold.findFee m q h N + 8)

theorem check_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (check D hh k t).steps ≤ fee m q h N :=
  Cost.every_steps List.length_finRange.le fun i _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Cost.scan_mono len le_rfl)
      (BoundedProfile.least_steps h i len views)) (Fold.find_steps _ _ _ _ _ len views)) 8

theorem fee_poly {m q h N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound N) : PolyBound (fun z ↦ fee (m z) (q z) (h z) (N z)) :=
  let n := pq.add (PolyBound.const 1)
  scan_poly n ((((scan_poly n (PolyBound.const 16)).add (BoundedProfile.poly pm pq ph)).add
    (Fold.find_poly pm pq ph pr)).add (PolyBound.const 8))

end Native

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
